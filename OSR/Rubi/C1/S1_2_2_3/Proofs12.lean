module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_3.Stated5
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

end OSR.Rubi.S1_2_2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule99_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule99.conditions rule99.body rule99.result rule99.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule99, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, ⟨k1, rfl⟩, -, ⟨k2, hi1⟩, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k2 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H10 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k2 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k2 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k2 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k2 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k2 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k2 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (k2 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H10))⟩, hp1.1, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
  have hx2 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize (d + e * x ^ 2) ^ k1 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k2 = X3 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule99_v2fractional_real : CRule.HoldsFX rule99.heads rule99 .real :=
  ⟨by simp [Supported, rule99.heads], fun E _ => rule99_linear (Laws.realWith E)⟩

theorem rule99_v2fractional_complex : CRule.HoldsFX rule99.heads rule99 .complex :=
  ⟨by simp [Supported, rule99.heads], fun E _ => rule99_linear (Laws.complexWith E)⟩

theorem rule100_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule100.conditions rule100.body rule100.result rule100.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule100, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, -, ⟨k2, hi1⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H8 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k2 - 1) = (a + c * x ^ 4) ^ k2 * (a + c
      * x ^ 4)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k2 - 1) = (a + c * x ^ 4) ^ k2 * (a + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.half_pow (v := a + c * x ^ 4) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k2 * (a + c * x ^ 4)⁻¹)) (k2 - 1) H8
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.int_pow (v := a + c * x ^ 4) (e := (k2 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H8))⟩, hp1.1, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hs1 := L.root_sq _ hr1
  generalize (d + e * x ^ 2) ^ k1 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k2 = X3 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule100_v2fractional_real : CRule.HoldsFX rule100.heads rule100 .real :=
  ⟨by simp [Supported, rule100.heads], fun E _ => rule100_linear (Laws.realWith E)⟩

theorem rule100_v2fractional_complex : CRule.HoldsFX rule100.heads rule100 .complex :=
  ⟨by simp [Supported, rule100.heads], fun E _ => rule100_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_2_3
