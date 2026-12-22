module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C5.S5_1_5.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_5

end OSR.Rubi.S5_1_5

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S5_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule55_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule55, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1⟩ := hc
  obtain ⟨⟨H2, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.int_pow (v := I.fn .arcsin (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arcsin (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H5, hp1.1⟩, H2, H3, H4⟩, ?_⟩
  ring

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads, Heads.polyQ], fun E _ => rule55_linear (Laws.realWith E)⟩

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  ⟨by simp [Supported, rule55.heads, Heads.polyQ], fun E _ => rule55_linear (Laws.complexWith E)⟩

theorem rule56_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule56.conditions rule56.body rule56.result rule56.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule56, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1⟩ := hc
  obtain ⟨⟨H2, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.int_pow (v := I.fn .arccos (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arccos (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H5, hp1.1⟩, H2, H3, H4⟩, ?_⟩
  ring

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads, Heads.polyQ], fun E _ => rule56_linear (Laws.realWith E)⟩

theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  ⟨by simp [Supported, rule56.heads, Heads.polyQ], fun E _ => rule56_linear (Laws.complexWith E)⟩

theorem rule57_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule57, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, H7, H8⟩

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads, Heads.polyQ], fun E _ => rule57_linear (Laws.realWith E)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads, Heads.polyQ], fun E _ => rule57_linear (Laws.complexWith E)⟩

theorem rule58_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule58, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, H7, H8⟩

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads, Heads.polyQ], fun E _ => rule58_linear (Laws.realWith E)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads, Heads.polyQ], fun E _ => rule58_linear (Laws.complexWith E)⟩

theorem rule59_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule59, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H5, H6, H7⟩, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination -(d * (c
      * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination -(d * (c
      * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp1 := L.half_pow (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hp2 := L.int_pow (v := I.fn .arcsin (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arcsin (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H9, hp2.1⟩, H5, H6, H7⟩, ?_⟩
  ring

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real :=
  ⟨by simp [Supported, rule59.heads, Heads.polyQ], fun E _ => rule59_linear (Laws.realWith E)⟩

theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  ⟨by simp [Supported, rule59.heads, Heads.polyQ], fun E _ => rule59_linear (Laws.complexWith E)⟩

theorem rule60_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule60.conditions rule60.body rule60.result rule60.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule60, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H5, H6, H7⟩, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination -(d * (c
      * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination -(d * (c
      * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp1 := L.half_pow (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hp2 := L.int_pow (v := I.fn .arccos (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arccos (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H9, hp2.1⟩, H5, H6, H7⟩, ?_⟩
  ring

theorem rule60_v2fractional_real : CRule.HoldsFX rule60.heads rule60 .real :=
  ⟨by simp [Supported, rule60.heads, Heads.polyQ], fun E _ => rule60_linear (Laws.realWith E)⟩

theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  ⟨by simp [Supported, rule60.heads, Heads.polyQ], fun E _ => rule60_linear (Laws.complexWith E)⟩

theorem rule61_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule61.conditions rule61.body rule61.result rule61.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule61, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c
      * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c
      * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp1 := L.half_pow (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H10
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, ⟨H7, H8, H9⟩, H11, hp2.1⟩, ?_⟩
  ring

theorem rule61_v2fractional_real : CRule.HoldsFX rule61.heads rule61 .real :=
  ⟨by simp [Supported, rule61.heads, Heads.polyQ], fun E _ => rule61_linear (Laws.realWith E)⟩

theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex :=
  ⟨by simp [Supported, rule61.heads, Heads.polyQ], fun E _ => rule61_linear (Laws.complexWith E)⟩

theorem rule62_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule62, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c
      * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c
      * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp1 := L.half_pow (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H10
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, ⟨H7, H8, H9⟩, H11, hp2.1⟩, ?_⟩
  ring

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads, Heads.polyQ], fun E _ => rule62_linear (Laws.realWith E)⟩

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads, Heads.polyQ], fun E _ => rule62_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S5_1_5
