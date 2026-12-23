module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_2_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.fn .csc (e + f * x)) (e := (k1 : 𝕜)) (r :=
      (a + b * I.fn .csc (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_shift (n := k2) H2 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k2 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k2 * d ^ k2 * (a - b * I.fn .csc (e + f * x)) ^ k2 * (b ^ k2)⁻¹) k2
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k2 = -k2 by ring, hz1])
  have hp3 := L.int_pow (v := -(a * d) / b) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * a ^ k2 * d ^ k2 *
      (b ^ k2)⁻¹) k2 (H4)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b, show
            (-1 : ℤ) * k2 = -k2 by ring, hz1])
  have hn2 : 1 + d * (-(a * d) / b)⁻¹ * I.fn .csc (e + f * x) ≠ 0 := by
    rw [show 1 + d * (-(a * d) / b)⁻¹ * I.fn .csc (e + f * x) = ((a - b * I.fn .csc (e + f * x))) /
        (a) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (hn1) (H1)
  have hz2 : a ^ (-k2) = (a ^ k2)⁻¹ := zpow_shift (n := k2) H1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := 1 + d * (-(a * d) / b)⁻¹ * I.fn .csc (e + f * x)) (e := (k2 : 𝕜))
      (r := (a - b * I.fn .csc (e + f * x)) ^ k2 * (a ^ k2)⁻¹) k2 (hn2)
      (by push_cast; ring) (by
      rw [show 1 + d * (-(a * d) / b)⁻¹ * I.fn .csc (e + f * x) = (a - b * I.fn .csc
          (e + f * x)) * a ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow,
            ← zpow_mul a, show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H4, H8⟩, hp4.1⟩, H8, hp1.1⟩, hp3.1, ?_⟩
  have hx1 : a ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx2 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize (a + b * X1) ^ k1 = X2 at *
  generalize (-1 : 𝕜) ^ k2 = X3 at *
  generalize d ^ k2 = X4 at *
  generalize (a - b * X1) ^ k2 = X5 at *
  generalize b ^ k2 = X6 at *
  generalize a ^ k2 = X7 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_reduction Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_reduction Laws.complex

end

end OSR.Rubi.S4_5_2_1
