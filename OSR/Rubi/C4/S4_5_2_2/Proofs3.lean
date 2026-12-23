module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_2_2.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_2_2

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

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "d" = d, env "b" = b,
      env "m" = m, env "n" = n at *
  have hw0 : c + d * (I.sin (e + f * x))⁻¹ ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (c + d * (I.sin (e + f * x))⁻¹) n)
  have key0 : a + b * (I.sin (e + f * x))⁻¹ = -(a * c) * I.cos (e + f * x) ^ 2 * (I.sin
      (e + f * x))⁻¹ ^ 2 * (c + d * (I.sin (e + f * x))⁻¹)⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    have hi : I.sin (e + f * x) * (I.sin (e + f * x))⁻¹ = 1 := mul_inv_cancel₀ (L.fn.csc_ne _
        (by tauto))
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination (I.sin (e + f * x))⁻¹ * h₁ + (I.sin (e + f * x))⁻¹ ^ 2 * h₃ + a * c * (I.sin
        (e + f * x))⁻¹ ^ 2 * L.fn.sq (e + f * x) - a * c * (I.sin (e + f * x) * (I.sin
        (e + f * x))⁻¹ + 1) * hi
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, rfl⟩, Ho1, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H8)
  have hn1 : a * I.sin (e + f * x) - b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * (I.sin (e + f * x))⁻¹ = (a * I.sin (e + f * x) - b) * (-d /
        (b * I.sin (e + f * x))) by
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), h, zero_mul])
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * (-(a * d) / b)) * I.cos (e + f * x) ^ 2 * (I.sin (e + f * x))⁻¹ ^ 2 *
        (-(a * d) / b + d * (I.sin (e + f * x))⁻¹)⁻¹ = I.cos (e + f * x) * (-(a ^ 2 * I.cos
        (e + f * x)) / (I.sin (e + f * x) * (a * I.sin (e + f * x) - b))) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz2 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_shift (n :=
      k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.csc_ne _ H8) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a * I.sin (e + f * x) - b) ^ (-k1) = ((a * I.sin (e + f * x) - b) ^ k1)⁻¹ :=
      zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := -(a * (-(a * d) / b)) * I.cos (e + f * x) ^ 2 * (I.sin
      (e + f * x))⁻¹ ^ 2 * (-(a * d) / b + d * (I.sin (e + f * x))⁻¹)⁻¹) (e := (k1 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k1 * (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * (I.sin (e + f * x) ^ k1)⁻¹ *
      ((a * I.sin (e + f * x) - b) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show -(a * (-(a * d) / b)) * I.cos (e + f * x) ^ 2 * (I.sin (e + f * x))⁻¹ ^ 2 *
          (-(a * d) / b + d * (I.sin (e + f * x))⁻¹)⁻¹ = (-1 : 𝕜) * a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * I.sin (e + f * x) ^ (-1 : ℤ) * (a * I.sin (e + f * x) - b) ^
          (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, ← zpow_mul a, ← zpow_mul (I.cos
            (e + f * x)), ← zpow_mul (I.sin (e + f * x)), ← zpow_mul (a * I.sin (e + f * x) - b),
            show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3, hz4])
  have hz5 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_shift (n := k2) H3 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : I.sin (e + f * x) ^ (-k2) = (I.sin (e + f * x) ^ k2)⁻¹ := zpow_shift (n := k2)
      (L.fn.csc_ne _ H8) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := -(a * d) / b + d * (I.sin (e + f * x))⁻¹) (e := (k2 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k2 * d ^ k2 * (a * I.sin (e + f * x) - b) ^ k2 * (b ^ k2)⁻¹ * (I.sin
      (e + f * x) ^ k2)⁻¹) k2 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * (I.sin (e + f * x))⁻¹ = (-1 : 𝕜) * d * (a * I.sin
          (e + f * x) - b) * b ^ (-1 : ℤ) * I.sin (e + f * x) ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, ← zpow_mul b, ← zpow_mul (I.sin (e + f * x)), show
            (-1 : ℤ) * k2 = -k2 by ring, hz5, hz6])
  have hz7 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) H3 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := -1 * a * (-(a * d) / b)) (e := (k1 : 𝕜)) (r := d ^ k1 *
      (a ^ k1) ^ 2 * (b ^ k1)⁻¹) k1 (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H5))
      (by push_cast; ring) (by
      rw [show -1 * a * (-(a * d) / b) = d * a ^ (2 : ℤ) * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul b, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz7])
  have hn3 : I.cos (e + f * x) * (I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show I.cos (e + f * x) * (I.sin (e + f * x))⁻¹ = (I.cos (e + f * x)) / (I.sin
        (e + f * x)) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1)]
    exact div_ne_zero (hn2) ((L.fn.csc_ne _ H8))
  have hz8 : I.sin (e + f * x) ^ (-(2 * k1)) = ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹ := zpow_shift (n :=
      k1) (L.fn.csc_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.cos (e + f * x) ^ k1) ^ 2 * ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show I.cos (e + f * x) * (I.sin (e + f * x))⁻¹ = I.cos (e + f * x) * I.sin (e + f * x) ^
          (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow,
            ← zpow_mul (I.sin (e + f * x)), show (-1 : ℤ) *
            (2 * k1) = -(2 * k1) by ring, hz2, hz8])
  have hz9 : (-1 : 𝕜) ^ (-k1 + k2) = (-1 : 𝕜) ^ k2 * ((-1 : 𝕜) ^ k1)⁻¹ := zpow_shift₂ (m := k2)
      (n := k1) (by norm_num) 1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz10 : d ^ (-k1 + k2) = d ^ k2 * (d ^ k1)⁻¹ := zpow_shift₂ (m := k2) (n := k1) H6 1 (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz11 : (a * I.sin (e + f * x) - b) ^ (-k1 + k2) = (a * I.sin (e + f * x) - b) ^ k2 *
      ((a * I.sin (e + f * x) - b) ^ k1)⁻¹ := zpow_shift₂ (m := k2) (n := k1) hn1 1 (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz12 : b ^ (k1 - k2) = b ^ k1 * (b ^ k2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) H3 1 (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz13 : I.sin (e + f * x) ^ (k1 - k2) = I.sin (e + f * x) ^ k1 * (I.sin
      (e + f * x) ^ k2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (L.fn.csc_ne _ H8) 1 (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.int_pow (v := -(a * d) / b + d * (I.sin (e + f * x))⁻¹) (e := (k2 : 𝕜) + -1 *
      (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * ((-1 : 𝕜) ^ k1)⁻¹ * (d ^ k2 * (d ^ k1)⁻¹) * ((a * I.sin
      (e + f * x) - b) ^ k2 * ((a * I.sin (e + f * x) - b) ^ k1)⁻¹) * (b ^ k1 * (b ^ k2)⁻¹) *
      (I.sin (e + f * x) ^ k1 * (I.sin (e + f * x) ^ k2)⁻¹)) (-k1 + k2) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * (I.sin (e + f * x))⁻¹ = (-1 : 𝕜) * d * (a * I.sin
          (e + f * x) - b) * b ^ (-1 : ℤ) * I.sin (e + f * x) ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, ← zpow_mul b, ← zpow_mul (I.sin (e + f * x)), show (-1 : ℤ) *
            (-k1 + k2) = k1 - k2 by ring, hz9, hz10, hz11, hz12, hz13])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H11, (L.fn.cot_of _ (L.fn.csc_ne _ H8)), hp4.1⟩, H11, hp5.1⟩, hp3.1, ?_⟩
  refine eq_of_relation ((-((-1 : 𝕜) ^ k2 * (a * I.sin (e + f * x) - b) ^ k2 * (a ^ k1) ^ 2 *
      (I.cos (e + f * x) ^ k1) ^ 2 * d ^ k2)) / ((-1 : 𝕜) ^ k1 * (a * I.sin
      (e + f * x) - b) ^ k1 * b ^ k2 * I.sin (e + f * x) ^ k1 * I.sin (e + f * x) ^ k2 * I.sin
      (e + f * x))) (show ((-1 : 𝕜) ^ k1) ^ 2 = 1 by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num) ?_
  have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx3 : (a * I.sin (e + f * x) - b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx5 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H3)
  have hx6 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  have hx7 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H8))
  have hx8 : I.sin (e + f * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.fn.csc_ne _ H8))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize (a * X1 - b) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize d ^ k2 = X9 at *
  generalize (a * X1 - b) ^ k2 = X10 at *
  generalize b ^ k2 = X11 at *
  generalize X1 ^ k2 = X12 at *
  generalize d ^ k1 = X13 at *
  generalize b ^ k1 = X14 at *
  field_simp <;> ring

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_reduction Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "c" = c,
      env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  have hw0 : c + d * (I.sin (e + f * x))⁻¹ ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (c + d * (I.sin (e + f * x))⁻¹) n)
  have key0 : a + b * (I.sin (e + f * x))⁻¹ = -(a * c) * I.cos (e + f * x) ^ 2 * (I.sin
      (e + f * x))⁻¹ ^ 2 * (c + d * (I.sin (e + f * x))⁻¹)⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    have hi : I.sin (e + f * x) * (I.sin (e + f * x))⁻¹ = 1 := mul_inv_cancel₀ (L.fn.csc_ne _
        (by tauto))
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination (I.sin (e + f * x))⁻¹ * h₁ + (I.sin (e + f * x))⁻¹ ^ 2 * h₃ + a * c * (I.sin
        (e + f * x))⁻¹ ^ 2 * L.fn.sq (e + f * x) - a * c * (I.sin (e + f * x) * (I.sin
        (e + f * x))⁻¹ + 1) * hi
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, rfl⟩, Ho1, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14, H15⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H10)
  have hn1 : a * I.sin (e + f * x) - b ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by
    rw [show -(a * d) / b + d * (I.sin (e + f * x))⁻¹ = (a * I.sin (e + f * x) - b) * (-d /
        (b * I.sin (e + f * x))) by
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), h, zero_mul])
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_shift (n := k1) H4 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * (-(a * d) / b)) * I.cos (e + f * x) ^ 2 * (I.sin (e + f * x))⁻¹ ^ 2 *
        (-(a * d) / b + d * (I.sin (e + f * x))⁻¹)⁻¹ = I.cos (e + f * x) * (-(a ^ 2 * I.cos
        (e + f * x)) / (I.sin (e + f * x) * (a * I.sin (e + f * x) - b))) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz2 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_shift (n :=
      k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.csc_ne _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a * I.sin (e + f * x) - b) ^ (-k1) = ((a * I.sin (e + f * x) - b) ^ k1)⁻¹ :=
      zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := -(a * (-(a * d) / b)) * I.cos (e + f * x) ^ 2 * (I.sin
      (e + f * x))⁻¹ ^ 2 * (-(a * d) / b + d * (I.sin (e + f * x))⁻¹)⁻¹) (e := (k1 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k1 * (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * (I.sin (e + f * x) ^ k1)⁻¹ *
      ((a * I.sin (e + f * x) - b) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H13)
      (by push_cast; ring) (by
      rw [show -(a * (-(a * d) / b)) * I.cos (e + f * x) ^ 2 * (I.sin (e + f * x))⁻¹ ^ 2 *
          (-(a * d) / b + d * (I.sin (e + f * x))⁻¹)⁻¹ = (-1 : 𝕜) * a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * I.sin (e + f * x) ^ (-1 : ℤ) * (a * I.sin (e + f * x) - b) ^
          (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, ← zpow_mul a, ← zpow_mul (I.cos
            (e + f * x)), ← zpow_mul (I.sin (e + f * x)), ← zpow_mul (a * I.sin (e + f * x) - b),
            show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3, hz4])
  have hz5 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_shift (n := k2) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : I.sin (e + f * x) ^ (-k2) = (I.sin (e + f * x) ^ k2)⁻¹ := zpow_shift (n := k2)
      (L.fn.csc_ne _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := -(a * d) / b + d * (I.sin (e + f * x))⁻¹) (e := (k2 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k2 * d ^ k2 * (a * I.sin (e + f * x) - b) ^ k2 * (b ^ k2)⁻¹ * (I.sin
      (e + f * x) ^ k2)⁻¹) k2 (L.pow.ne_zero _ _ H15)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * (I.sin (e + f * x))⁻¹ = (-1 : 𝕜) * d * (a * I.sin
          (e + f * x) - b) * b ^ (-1 : ℤ) * I.sin (e + f * x) ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, ← zpow_mul b, ← zpow_mul (I.sin (e + f * x)), show
            (-1 : ℤ) * k2 = -k2 by ring, hz5, hz6])
  have hz7 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := -1 * a * (-(a * d) / b)) (e := (k1 : 𝕜)) (r := d ^ k1 *
      (a ^ k1) ^ 2 * (b ^ k1)⁻¹) k1 (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H7))
      (by push_cast; ring) (by
      rw [show -1 * a * (-(a * d) / b) = d * a ^ (2 : ℤ) * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul b, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz7])
  have hn3 : I.cos (e + f * x) * (I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show I.cos (e + f * x) * (I.sin (e + f * x))⁻¹ = (I.cos (e + f * x)) / (I.sin
        (e + f * x)) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1)]
    exact div_ne_zero (hn2) ((L.fn.csc_ne _ H10))
  have hz8 : I.sin (e + f * x) ^ (-(2 * k1)) = ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹ := zpow_shift (n :=
      k1) (L.fn.csc_ne _ H10) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.cos (e + f * x) ^ k1) ^ 2 * ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show I.cos (e + f * x) * (I.sin (e + f * x))⁻¹ = I.cos (e + f * x) * I.sin (e + f * x) ^
          (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow,
            ← zpow_mul (I.sin (e + f * x)), show (-1 : ℤ) *
            (2 * k1) = -(2 * k1) by ring, hz2, hz8])
  have hz9 : (-1 : 𝕜) ^ (-k1 + k2) = (-1 : 𝕜) ^ k2 * ((-1 : 𝕜) ^ k1)⁻¹ := zpow_shift₂ (m := k2)
      (n := k1) (by norm_num) 1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz10 : d ^ (-k1 + k2) = d ^ k2 * (d ^ k1)⁻¹ := zpow_shift₂ (m := k2) (n := k1) H8 1 (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz11 : (a * I.sin (e + f * x) - b) ^ (-k1 + k2) = (a * I.sin (e + f * x) - b) ^ k2 *
      ((a * I.sin (e + f * x) - b) ^ k1)⁻¹ := zpow_shift₂ (m := k2) (n := k1) hn1 1 (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz12 : b ^ (k1 - k2) = b ^ k1 * (b ^ k2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) H5 1 (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz13 : I.sin (e + f * x) ^ (k1 - k2) = I.sin (e + f * x) ^ k1 * (I.sin
      (e + f * x) ^ k2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (L.fn.csc_ne _ H10) 1 (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.int_pow (v := -(a * d) / b + d * (I.sin (e + f * x))⁻¹) (e := (k2 : 𝕜) + -1 *
      (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * ((-1 : 𝕜) ^ k1)⁻¹ * (d ^ k2 * (d ^ k1)⁻¹) * ((a * I.sin
      (e + f * x) - b) ^ k2 * ((a * I.sin (e + f * x) - b) ^ k1)⁻¹) * (b ^ k1 * (b ^ k2)⁻¹) *
      (I.sin (e + f * x) ^ k1 * (I.sin (e + f * x) ^ k2)⁻¹)) (-k1 + k2) ((L.pow.ne_zero _ _ H15))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * (I.sin (e + f * x))⁻¹ = (-1 : 𝕜) * d * (a * I.sin
          (e + f * x) - b) * b ^ (-1 : ℤ) * I.sin (e + f * x) ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, ← zpow_mul b, ← zpow_mul (I.sin (e + f * x)), show (-1 : ℤ) *
            (-k1 + k2) = k1 - k2 by ring, hz9, hz10, hz11, hz12, hz13])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H14, H11⟩, (L.fn.cot_of _ (L.fn.csc_ne _ H10)), hp4.1⟩, H14, hp5.1⟩, hp3.1, ?_⟩
  refine eq_of_relation ((-(P.pow (g * (I.sin (e + f * x))⁻¹) p * (-1 : 𝕜) ^ k2 * (a * I.sin
      (e + f * x) - b) ^ k2 * (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * d ^ k2)) /
      ((-1 : 𝕜) ^ k1 * (a * I.sin (e + f * x) - b) ^ k1 * b ^ k2 * I.sin (e + f * x) ^ k1 * I.sin
      (e + f * x) ^ k2)) (show ((-1 : 𝕜) ^ k1) ^ 2 = 1 by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num) ?_
  have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx3 : (a * I.sin (e + f * x) - b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx5 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H5)
  have hx6 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx7 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H10))
  have hx8 : I.sin (e + f * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.fn.csc_ne _ H10))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X1⁻¹) p = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X2 ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  generalize (a * X1 - b) ^ k1 = X8 at *
  generalize (-1 : 𝕜) ^ k2 = X9 at *
  generalize d ^ k2 = X10 at *
  generalize (a * X1 - b) ^ k2 = X11 at *
  generalize b ^ k2 = X12 at *
  generalize X1 ^ k2 = X13 at *
  generalize d ^ k1 = X14 at *
  generalize b ^ k1 = X15 at *
  field_simp <;> ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_reduction Laws.real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_reduction Laws.complex

end

end OSR.Rubi.S4_5_2_2
