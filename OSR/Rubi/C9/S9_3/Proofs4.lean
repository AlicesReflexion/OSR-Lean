module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_3.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule64_v2fractional_real : CRule.HoldsFX rule64.heads rule64 .real :=
  ⟨by simp [Supported, rule64.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex :=
  ⟨by simp [Supported, rule64.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S9_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule48_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := 4) (e := (k1 : 𝕜)) (r := ((2 : 𝕜) ^ k1) ^ 2) k1 (by norm_num)
      (by ring) (by
      rw [show 4 = (2 : 𝕜) ^ (2 : ℤ) by ring, ← zpow_mul (2 : 𝕜), show (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2] at H8 ⊢
  have hn2 : 2 * P.pow x n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c * P.pow x n ^ 2 = (2 * P.pow x n
        * c + b) * ((2 * P.pow x n * c + b) / (4
        * c)) by (generalize P.pow x n = X1 at *; field_simp; ring), h, zero_mul])
  have hz2 : (2 * P.pow x n * c + b) ^ (2 * k1) = ((2 * P.pow x n
      * c + b) ^ k1) ^ 2 := zpow_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat,
      pow_zero, mul_one])
  have hz3 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow x n * c + b) ^ k1) ^ 2
      * (((2 : 𝕜) ^ k1) ^ 2)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c * P.pow x n ^ 2 = (2 * P.pow x n
          * c + b) ^ (2 : ℤ) * (2 : 𝕜) ^ (-2 : ℤ)
          * c ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (2 * P.pow x n * c + b), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn3 : b + 2 * c * P.pow x n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.int_pow (v := b + 2 * c * P.pow x n) (e := 2 * (k1 : 𝕜)) (r := ((2 * P.pow x n
      * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow x n = (2 * P.pow x n * c + b) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨H5, H6, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩,
      mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 (by norm_num)))) ((zpow_ne_zero k1 H3))⟩, ?_⟩
  ring

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_linear (Laws.realWith E)⟩

theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S9_3
