module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.FractionalPower.WithExt
public import OSR.Rubi.C6.S6_7_8.Proofs8
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: constants taken out, and the integrand in terms of powers, over ℝ and over ℂ off the cuts -/

namespace OSR.Rubi.S6_7_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hF
  have p1 := log_value X b h2
  have h4 : P.pow (c * P.pow x n) b * 2⁻¹ + -1 * 1 * (2 * P.pow (c * P.pow x n) b)⁻¹ =
      I.fn .sinh (b * I.ln (c * P.pow x n)) := by
    rw [p1.2, L.fn.sinh_exp, mul_inv]; ring
  rw [h4]
  exact ⟨⟨⟨⟨h1, p1.1⟩, ⟨h1, p1.1⟩, mul_ne_zero two_ne_zero (L.pow_ne p1.1)⟩, h3⟩, rfl⟩

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule1])
      (by simp [rule1]) (by decide) (by decide))
    fun E _ => rule1_exp (Laws.offLog E) (logPower_offLog E)

theorem rule2_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hF
  have p1 := log_value X b h2
  have h4 : P.pow (c * P.pow x n) b * 2⁻¹ + 1 * (2 * P.pow (c * P.pow x n) b)⁻¹ =
      I.fn .cosh (b * I.ln (c * P.pow x n)) := by
    rw [p1.2, L.fn.cosh_exp, mul_inv]; ring
  rw [h4]
  exact ⟨⟨⟨⟨h1, p1.1⟩, ⟨h1, p1.1⟩, mul_ne_zero two_ne_zero (L.pow_ne p1.1)⟩, h3⟩, rfl⟩

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule2.heads])
    (fun _ _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule2])
      (by simp [rule2]) (by decide) (by decide))
    fun E _ => rule2_exp (Laws.offLog E) (logPower_offLog E)

theorem rule7_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hq⟩ := hc
  have hd : d ≠ 0 := by rintro rfl; norm_num at hq
  have hb : b ≠ 0 := by rintro rfl; norm_num at hq
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hk0 : (k : 𝕜) ≠ 0 := fun h => by rw [h] at hq; norm_num at hq
  have hw := L.pow.ne_zero _ _ h2
  have p1 := log_value X (-1 * (k : 𝕜)⁻¹) h1
  have p2 := log_value X (1 * (k : 𝕜)⁻¹) h1
  have h3 : -1 * I.exp (-1 * a * b * d ^ 2 * k) * P.pow x (-1 * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k) * P.pow x (1 * (k : 𝕜)⁻¹) =
        2 * b * d * k * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, mul_assoc, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.sinh_exp]
    have h4 : (b * d * k - 1) * (b * d * k + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : (k : 𝕜)⁻¹ = b * d := by field_simp; linear_combination -h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h5
    · have h6 : (k : 𝕜)⁻¹ = -(b * d) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h5
  have h0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) hb) hd) hk0
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k hb rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hd rfl rfl
  have q4 := L.int_pow (e := (k : 𝕜)) k hk0 rfl rfl
  have q5 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero h0 hw) rfl rfl
  have q6 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, ← mul_zpow, ← mul_zpow, ← mul_zpow]
  refine ⟨⟨⟨⟨hk0, p1.1⟩, hk0, p2.1⟩, q5.1⟩, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, zpow_ne_zero k h0⟩, ?_⟩
  rw [mul_zpow _ (I.fn .sinh _), one_mul, inv_mul_cancel_left₀ (zpow_ne_zero k h0)]

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule7.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule7_exp (Laws.offLog E) (logPower_offLog E)

theorem rule8_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hq⟩ := hc
  have hd : d ≠ 0 := by rintro rfl; norm_num at hq
  have hb : b ≠ 0 := by rintro rfl; norm_num at hq
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hk0 : (k : 𝕜) ≠ 0 := fun h => by rw [h] at hq; norm_num at hq
  have hw := L.pow.ne_zero _ _ h2
  have p1 := log_value X (-1 * (k : 𝕜)⁻¹) h1
  have p2 := log_value X (1 * (k : 𝕜)⁻¹) h1
  have h3 : I.exp (-1 * a * b * d ^ 2 * k) * P.pow x (-1 * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k) * P.pow x (1 * (k : 𝕜)⁻¹) =
        2 * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.cosh_exp]
    have h4 : (b * d * k - 1) * (b * d * k + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : (k : 𝕜)⁻¹ = b * d := by field_simp; linear_combination -h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      ring
    · have h6 : (k : 𝕜)⁻¹ = -(b * d) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k + -1 * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; linear_combination -a * d * h5,
        show a * b * d ^ 2 * k + 1 * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b * I.ln x)) by
          rw [h6]; linear_combination a * d * h5, L.fn.exp_neg]
      ring
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q5 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) hw) rfl rfl
  have q6 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  have h7 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [h3, q1.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk0, p1.1⟩, hk0, p2.1⟩, q5.1⟩, ⟨q1.1, h7⟩, ?_⟩
  rw [mul_zpow, one_mul, inv_mul_cancel_left₀ h7]

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule8.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule8_exp (Laws.offLog E) (logPower_offLog E)

theorem rule19_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hq, hm1⟩ := hc
  have hm : m + 1 ≠ 0 := fun h => hm1 (by linear_combination h)
  have hm2 : (m + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hd : d ≠ 0 := by rintro rfl; exact hm2 (by linear_combination -hq)
  have hb : b ≠ 0 := by rintro rfl; exact hm2 (by linear_combination -hq)
  obtain ⟨h00, ⟨h1, -⟩, h2⟩ := hF
  have hk0 : (k : 𝕜) ≠ 0 := fun h => hm2 (by rw [h] at hq; linear_combination -hq)
  have hw := L.pow.ne_zero _ _ h2
  have p1 := log_value X (-1 * (m + 1) * (k : 𝕜)⁻¹) h1
  have p2 := log_value X ((m + 1) * (k : 𝕜)⁻¹) h1
  have h3 : -1 * I.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x (-1 * (m + 1) * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x ((m + 1) * (k : 𝕜)⁻¹) =
        2 * b * d * k * (m + 1)⁻¹ * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, mul_assoc, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.sinh_exp]
    have h4 : (b * d * k - (m + 1)) * (b * d * k + (m + 1)) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : b = (m + 1) * (k : 𝕜)⁻¹ * d⁻¹ := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d
          * (a + b * I.ln x)) by
          rw [h6]; field_simp; ring,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; field_simp, L.fn.exp_neg]
      have h7 : b * d * k * (m + 1)⁻¹ = 1 := by field_simp; linear_combination h5
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h7
    · have h6 : b = -((m + 1) * (k : 𝕜)⁻¹ * d⁻¹) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d
          * (a + b * I.ln x) by
          rw [h6]; field_simp,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b
            * I.ln x)) by
          rw [h6]; field_simp; ring, L.fn.exp_neg]
      have h7 : b * d * k * (m + 1)⁻¹ = -1 := by field_simp; linear_combination h5
      linear_combination (-(I.exp (d * (a + b * I.ln x)) - (I.exp (d * (a + b * I.ln x)))⁻¹)) * h7
  have h0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) hb) hd) hk0
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k hb rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hd rfl rfl
  have q4 := L.int_pow (e := (k : 𝕜)) k hk0 rfl rfl
  have h8 : 2 * b * d * k * (m + 1)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hm)
  have q5 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero h8 hw) rfl rfl
  have q6 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  have q7 := L.int_pow (e := (k : 𝕜)) k hm rfl rfl
  rw [h3, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, ← mul_zpow, ← mul_zpow, ← mul_zpow]
  refine ⟨⟨h00, ⟨⟨hm, hk0, p1.1⟩, hm, hk0, p2.1⟩, q5.1⟩,
    ⟨q7.1, ⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, zpow_ne_zero k h0⟩, ?_⟩
  have h9 : (m + 1) ^ k ≠ 0 := zpow_ne_zero k hm
  have h10 : (2 * b * d * k) ^ k ≠ 0 := zpow_ne_zero k h0
  rw [mul_zpow _ (I.fn .sinh _), mul_zpow _ (m + 1)⁻¹, inv_zpow]
  field_simp

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule19.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule19_exp (Laws.offLog E) (logPower_offLog E)

theorem rule20_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hq, hm1⟩ := hc
  have hm : m + 1 ≠ 0 := fun h => hm1 (by linear_combination h)
  have hm2 : (m + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hd : d ≠ 0 := by rintro rfl; exact hm2 (by linear_combination -hq)
  have hb : b ≠ 0 := by rintro rfl; exact hm2 (by linear_combination -hq)
  obtain ⟨h00, ⟨h1, -⟩, h2⟩ := hF
  have hk0 : (k : 𝕜) ≠ 0 := fun h => hm2 (by rw [h] at hq; linear_combination -hq)
  have hw := L.pow.ne_zero _ _ h2
  have p1 := log_value X (-1 * (m + 1) * (k : 𝕜)⁻¹) h1
  have p2 := log_value X ((m + 1) * (k : 𝕜)⁻¹) h1
  have h3 : I.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x (-1 * (m + 1) * (k : 𝕜)⁻¹) +
      I.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * P.pow x ((m + 1) * (k : 𝕜)⁻¹) =
        2 * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p1.2, p2.2, ← L.fn.exp_add, ← L.fn.exp_add, L.fn.cosh_exp]
    have h4 : (b * d * k - (m + 1)) * (b * d * k + (m + 1)) = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : b = (m + 1) * (k : 𝕜)⁻¹ * d⁻¹ := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d
          * (a + b * I.ln x)) by
          rw [h6]; field_simp; ring,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d * (a + b * I.ln x) by
          rw [h6]; field_simp, L.fn.exp_neg]
      ring
    · have h6 : b = -((m + 1) * (k : 𝕜)⁻¹ * d⁻¹) := by field_simp; linear_combination h5
      rw [show -1 * a * b * d ^ 2 * k * (m + 1)⁻¹ + -1 * (m + 1) * (k : 𝕜)⁻¹ * I.ln x = d
          * (a + b * I.ln x) by
          rw [h6]; field_simp,
        show a * b * d ^ 2 * k * (m + 1)⁻¹ + (m + 1) * (k : 𝕜)⁻¹ * I.ln x = -(d * (a + b
            * I.ln x)) by
          rw [h6]; field_simp; ring, L.fn.exp_neg]
      ring
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q5 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) hw) rfl rfl
  have q6 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  have h7 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [h3, q1.2, q5.2, q6.2]
  refine ⟨⟨h00, ⟨⟨hm, hk0, p1.1⟩, hm, hk0, p2.1⟩, q5.1⟩, ⟨q1.1, h7⟩, ?_⟩
  rw [mul_zpow]
  field_simp

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule20.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule20_exp (Laws.offLog E) (logPower_offLog E)

theorem rule39_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.sech_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := log_value X (-1 * b * d * k) h1
  have p2 := log_value X (-2 * b * d) h1
  have h3 : 1 + I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p2.2, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.cosh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨p1.1, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .cosh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination e1

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule39.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule39_exp (Laws.offLog E) (logPower_offLog E)

theorem rule40_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.csch_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := log_value X (-1 * b * d * k) h1
  have p2 := log_value X (-2 * b * d) h1
  have h3 : 1 + -1 * I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p2.2, mul_assoc, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.sinh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
    ring
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨p1.1, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .sinh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination e1

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads], fun E _ => rule40_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule40.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule40_exp (Laws.offLog E) (logPower_offLog E)

theorem rule45_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule45, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.sech_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := log_value X (-1 * b * d * k) h1
  have p2 := log_value X (-2 * b * d) h1
  have h3 : 1 + I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p2.2, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.cosh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨⟨h0, p1.1⟩, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .cosh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination P.pow (e * x) m * e1

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule45.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule45_exp (Laws.offLog E) (logPower_offLog E)

theorem rule46_exp (L : Laws I P) (X : LogPower I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.csch_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := log_value X (-1 * b * d * k) h1
  have p2 := log_value X (-2 * b * d) h1
  have h3 : 1 + -1 * I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p2.2, mul_assoc, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.sinh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
    ring
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨⟨h0, p1.1⟩, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .sinh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination P.pow (e * x) m * e1

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_exp (Laws.realWith E) (logPower_realWith E)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule46.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule46_exp (Laws.offLog E) (logPower_offLog E)

end

end OSR.Rubi.S6_7_8
