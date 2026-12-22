module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_1_5.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_5

end OSR.Rubi.S7_1_5

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1⟩ := hc
  obtain ⟨⟨H2, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.int_pow (v := I.fn .arcsinh (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arcsinh (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H5, hp1.1⟩, H2, H3, H4⟩, ?_⟩
  ring

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads, Heads.polyQ], fun E _ => rule28_linear (Laws.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads, Heads.polyQ], fun E _ => rule28_linear (Laws.complexWith E)⟩

theorem rule29_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, H7, H8⟩

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads, Heads.polyQ], fun E _ => rule29_linear (Laws.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads, Heads.polyQ], fun E _ => rule29_linear (Laws.complexWith E)⟩

theorem rule30_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, rfl, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H5, H6, H7⟩, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination d * h)
  have hb1 : (d + c ^ 2 * d * x ^ 2) ^ k2 = d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow]
  have hp1 := L.half_pow (v := d + c ^ 2 * d
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + c ^ 2 * d * x ^ 2) 2 * (d ^ k2 * (c ^ 2
      * x ^ 2 + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hp2 := L.int_pow (v := I.fn .arcsinh (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arcsinh (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H9, hp2.1⟩, H5, H6, H7⟩, ?_⟩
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
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, rfl, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d * h)
  have hb1 : (d + c ^ 2 * d * x ^ 2) ^ k2 = d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow]
  have hp1 := L.half_pow (v := d + c ^ 2 * d
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + c ^ 2 * d * x ^ 2) 2 * (d ^ k2 * (c ^ 2
      * x ^ 2 + 1) ^ k2)) k2 H10
      (by ring) (by rw [hb1])
  have hn2 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, ⟨H7, H8, H9⟩, H11, hp2.1⟩, ?_⟩
  ring

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads, Heads.polyQ], fun E _ => rule31_linear (Laws.realWith E)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads, Heads.polyQ], fun E _ => rule31_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S7_1_5
