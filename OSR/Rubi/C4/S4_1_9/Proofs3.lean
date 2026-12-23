module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_9.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  exact ⟨⟨H8, ⟨H9, H10⟩, H11⟩, rfl⟩

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_linear (Laws.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_linear (Laws.complexWith E)⟩

theorem rule14_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  exact ⟨⟨H8, ⟨H9, H10⟩, H11⟩, rfl⟩

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_linear (Laws.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule23_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.reduction (derivative% rule23) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.sin (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.cos (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp2 := L.int_pow (v := I.sin (d + e * x)) (e := (k2 : 𝕜)) (r := I.sin (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hz2 : I.sin (d + e * x) ^ (2 * k2) = (I.sin (d + e * x) ^ k2) ^ 2 := zpow_shift (n := k2)
      (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := I.sin (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz2)
  have hp4 := L.int_pow (v := I.cos (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.pow.ne_zero _ _ H8)))
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true] at H11 ⊢
  have hn1 : (I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp5 := L.int_pow (v := a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2 = ((I.sin
          (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a) by ring, ])
  exact ⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_reduction Laws.real

theorem rule23_fractional_complex : rule23.HoldsF .complex := rule23_reduction Laws.complex

theorem rule24_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.reduction (derivative% rule24) rfl (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.cos (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.sin (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp2 := L.int_pow (v := I.cos (d + e * x)) (e := (k2 : 𝕜)) (r := I.cos (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hz2 : I.cos (d + e * x) ^ (2 * k2) = (I.cos (d + e * x) ^ k2) ^ 2 := zpow_shift (n := k2)
      (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := I.cos (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz2)
  have hp4 := L.int_pow (v := I.sin (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.pow.ne_zero _ _ H8)))
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.sin (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true] at H11 ⊢
  have hn1 : (I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp5 := L.int_pow (v := a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2 = ((I.cos
          (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a) by ring, ])
  exact ⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩

theorem rule24_fractional_real : rule24.HoldsF .real := rule24_reduction Laws.real

theorem rule24_fractional_complex : rule24.HoldsF .complex := rule24_reduction Laws.complex

theorem rule33_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.reduction (derivative% rule33) rfl (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.sin (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hz1 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (d + e * x) ^ (-(2 * k1)) = ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_shift (n :=
      k1) (L.fn.tan_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.sin (d + e * x) ^ k1) ^ 2 * ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) * (I.cos (d + e * x))⁻¹ = I.sin (d + e * x) * I.cos (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 := L.int_pow (v := I.sin (d + e * x)) (e := (k2 : 𝕜)) (r := I.sin (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz3 : I.sin (d + e * x) ^ (2 * k2) = (I.sin (d + e * x) ^ k2) ^ 2 := zpow_shift (n := k2)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := I.sin (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz3)
  have hp4 := L.int_pow (v := I.sin (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hz4 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.fn.tan_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.int_pow (v := I.cos (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.fn.tan_ne _ H8)))
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  have hn1 : (I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2 = ((I.sin
          (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a) by ring, ])
  simp only [hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp6.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.tan_ne _ H8)))⟩, ?_⟩
  ring

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_reduction Laws.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_reduction Laws.complex

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.cos (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.cot_ne _ H8)
  have hz1 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.sin (d + e * x) ^ (-(2 * k1)) = ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_shift (n :=
      k1) (L.fn.cot_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.cos (d + e * x) ^ k1) ^ 2 * ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * I.sin (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 := L.int_pow (v := I.cos (d + e * x)) (e := (k2 : 𝕜)) (r := I.cos (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz3 : I.cos (d + e * x) ^ (2 * k2) = (I.cos (d + e * x) ^ k2) ^ 2 := zpow_shift (n := k2)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := I.cos (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz3)
  have hp4 := L.int_pow (v := I.cos (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hz4 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.fn.cot_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.int_pow (v := I.sin (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.fn.cot_ne _ H8)))
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.sin (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  have hn1 : (I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2 = ((I.cos
          (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a) by ring, ])
  simp only [hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp6.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.cot_ne _ H8)))⟩, ?_⟩
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real

theorem rule34_fractional_complex : rule34.HoldsF .complex := rule34_reduction Laws.complex

theorem rule43_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.reduction (derivative% rule43) rfl (by decide) fun env hc x hF => ?_
  simp only [rule43, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.sin (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.cot_ne _ H8)
  have hn1 : I.cos (d + e * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * (1 / I.sin
        (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.sin (d + e * x) ^ (-(2 * k1)) = ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_shift (n :=
      k1) (L.fn.cot_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.cos (d + e * x) ^ k1) ^ 2 * ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * I.sin (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 := L.int_pow (v := I.sin (d + e * x)) (e := (k2 : 𝕜)) (r := I.sin (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz3 : I.sin (d + e * x) ^ (2 * k2) = (I.sin (d + e * x) ^ k2) ^ 2 := zpow_shift (n := k2)
      (L.fn.cot_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := I.sin (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz3)
  have hn2 : I.cos (d + e * x) ^ 2 ≠ 0 := by
    rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hp4 := L.int_pow (v := I.cos (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) k1 (hn2)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  have hz4 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.fn.cot_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.int_pow (v := I.sin (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.fn.cot_ne _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  have hn3 : (I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2 = ((I.sin
          (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a) by ring, ])
  simp only [hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp6.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.cot_ne _ H8)))⟩, ?_⟩
  ring

theorem rule43_fractional_real : rule43.HoldsF .real := rule43_reduction Laws.real

theorem rule43_fractional_complex : rule43.HoldsF .complex := rule43_reduction Laws.complex

theorem rule44_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.reduction (derivative% rule44) rfl (by decide) fun env hc x hF => ?_
  simp only [rule44, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.cos (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hn1 : I.sin (d + e * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show I.sin (d + e * x) * (I.cos (d + e * x))⁻¹ = I.sin (d + e * x) * (1 / I.cos
        (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (d + e * x) ^ (-(2 * k1)) = ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_shift (n :=
      k1) (L.fn.tan_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.sin (d + e * x) ^ k1) ^ 2 * ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) * (I.cos (d + e * x))⁻¹ = I.sin (d + e * x) * I.cos (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 := L.int_pow (v := I.cos (d + e * x)) (e := (k2 : 𝕜)) (r := I.cos (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz3 : I.cos (d + e * x) ^ (2 * k2) = (I.cos (d + e * x) ^ k2) ^ 2 := zpow_shift (n := k2)
      (L.fn.tan_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := I.cos (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz3)
  have hn2 : I.sin (d + e * x) ^ 2 ≠ 0 := by
    rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hp4 := L.int_pow (v := I.sin (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) k1 (hn2)
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.sin (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  have hz4 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_shift (n := k1)
      (L.fn.tan_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.int_pow (v := I.cos (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.fn.tan_ne _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  have hn3 : (I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2 = ((I.cos
          (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a) by ring, ])
  simp only [hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp6.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.tan_ne _ H8)))⟩, ?_⟩
  ring

theorem rule44_fractional_real : rule44.HoldsF .real := rule44_reduction Laws.real

theorem rule44_fractional_complex : rule44.HoldsF .complex := rule44_reduction Laws.complex

end

end OSR.Rubi.S4_1_9
