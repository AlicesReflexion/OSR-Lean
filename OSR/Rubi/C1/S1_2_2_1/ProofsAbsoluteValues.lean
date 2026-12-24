module

public import OSR.Rubi.C1.S1_2_2_1.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.2.2.1: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_2_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule6_corrected_fractional_real : rule6_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule6_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "u" = u, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a + b * x ^ n + c * x ^ (2 * n)) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M0))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp ((p) * Real.log (c * (e ^ 2)⁻¹)), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_defined (by assumption)
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = c * (e ^ 2)⁻¹ * (d + e * x ^ n) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c4))]; linear_combination c1
    have hv1 : b = ((-2) * c * d) / ((-1) * e) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c2 - (0) * hv0
    rw [hv0, hv1]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v4 : c * (e ^ 2)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log (c * (e ^ 2)⁻¹) + (2 * Real.log (d + e * x ^ n))) := by
    rw [e0]
    exact ((Real.log_mul v4 (pow_ne_zero 2 w3)).trans (congrArg₂ (· + ·) rfl (log_pow_of (n := 2) (c := 2) (by norm_num) rfl)))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have core : (|a + b * x ^ n + c * x ^ (2 * n)| ^ p * (|d + e * x ^ n| ^ (2 * p))⁻¹) = Real.exp ((p) * Real.log (c * (e ^ 2)⁻¹)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log (c * (e ^ 2)⁻¹)) * |d + e * x ^ n| ^ (2 * p) = |a + b * x ^ n + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (u * (d + e * x ^ n) ^ q * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (u * (d + e * x ^ n) ^ q * (s0)) * core)
      | (rw [← core]; ring)

theorem rule8_corrected_v2fractional_real : CRule.HoldsFX rule8_corrected.heads rule8_corrected .real := by
  refine ⟨by simp [Supported, rule8_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule8_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a + b * x ^ n + c * x ^ (2 * n)) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M0))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp ((p) * Real.log (b ^ 2 * (4 * c)⁻¹)), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = b ^ 2 * (4 * c)⁻¹ * (1 + 2 * c * x ^ n * b⁻¹) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : 1 + 2 * c * x ^ n * b⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v4 : b ^ 2 * (4 * c)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log (b ^ 2 * (4 * c)⁻¹) + (2 * Real.log (1 + 2 * c * x ^ n * b⁻¹))) := by
    rw [e0]
    exact ((Real.log_mul v4 (pow_ne_zero 2 v3)).trans (congrArg₂ (· + ·) rfl (log_pow_of (n := 2) (c := 2) (by norm_num) rfl)))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have core : (|a + b * x ^ n + c * x ^ (2 * n)| ^ p * (|1 + 2 * c * x ^ n * b⁻¹| ^ (2 * p))⁻¹) = Real.exp ((p) * Real.log (b ^ 2 * (4 * c)⁻¹)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log (b ^ 2 * (4 * c)⁻¹)) * |1 + 2 * c * x ^ n * b⁻¹| ^ (2 * p) = |a + b * x ^ n + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (s0)) * core)
      | (rw [← core]; ring)

theorem rule19_corrected_v2fractional_real : CRule.HoldsFX rule19_corrected.heads rule19_corrected .real := by
  refine ⟨by simp [Supported, rule19_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule19_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a + b * x ^ n + c * x ^ (2 * n)) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M0))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_defined (by assumption)
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = (d + e * x ^ n) * (a * d⁻¹ + c * x ^ n * e⁻¹) := by
    have hv0 : a = (d * (b * e + (-1) * c * d)) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c3))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v4 : a * d⁻¹ + c * x ^ n * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log (d + e * x ^ n) + Real.log (a * d⁻¹ + c * x ^ n * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w3 v4).trans (congrArg₂ (· + ·) rfl rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have core : (|a + b * x ^ n + c * x ^ (2 * n)| ^ p * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p) = |a + b * x ^ n + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (d + e * x ^ n) ^ q * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (d + e * x ^ n) ^ q * (s0)) * core)
      | (rw [← core]; ring)

theorem rule20_corrected_v2fractional_real : CRule.HoldsFX rule20_corrected.heads rule20_corrected .real := by
  refine ⟨by simp [Supported, rule20_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule20_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a + c * x ^ (2 * n)) (p := p) (t := t)
    (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_defined (by assumption)
  have e0 : a + c * x ^ (2 * n) = (d + e * x ^ n) * (a * d⁻¹ + c * x ^ n * e⁻¹) := by
    have hv0 : a = ((-1) * c * d ^ 2) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c3))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v4 : a * d⁻¹ + c * x ^ n * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ (2 * n)) = (Real.log (d + e * x ^ n) + Real.log (a * d⁻¹ + c * x ^ n * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w3 v4).trans (congrArg₂ (· + ·) rfl rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have core : (|a + c * x ^ (2 * n)| ^ p * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p) = |a + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (d + e * x ^ n) ^ q * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (d + e * x ^ n) ^ q * (s0)) * core)
      | (rw [← core]; ring)

theorem rule27_corrected_fractional_real : rule27_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule27_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc hT ⊢
  clear hc
  try casesm* _ ∧ _
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => b * x ^ 2 + c * x ^ 4) (p := p) (t := t)
    ((continuousAt_const.mul (continuousAt_id.pow 2)).add (continuousAt_const.mul (continuousAt_id.pow 4))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have e0 : b * x ^ 2 + c * x ^ 4 = x ^ 2 * (b + c * x ^ 2) := by
    first | (field_simp; done) | (field_simp; ring)
  have v0 : x ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v1 : b + c * x ^ 2 ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (b * x ^ 2 + c * x ^ 4) = ((2 * Real.log (x)) + Real.log (b + c * x ^ 2)) := by
    rw [e0]
    exact ((Real.log_mul (pow_ne_zero 2 v0) v1).trans (congrArg₂ (· + ·) (log_pow_of (n := 2) (c := 2) (by norm_num) rfl) rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have core : (|b * x ^ 2 + c * x ^ 4| ^ p * (|x| ^ (2 * p) * |b + c * x ^ 2| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|x| ^ (2 * p) * |b + c * x ^ 2| ^ p) = |b * x ^ 2 + c * x ^ 4| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (1 * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (1 * (s0)) * core)
      | (rw [← core]; ring)

theorem listRule2_corrected_v2fractional_real : CRule.HoldsFX listRule2_corrected.heads listRule2_corrected .real := by
  refine ⟨by simp [Supported, listRule2_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [listRule2_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  refine ⟨Real.exp ((p) * Real.log (a)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + b * x ^ 2 + c * x ^ 4 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + b * x ^ 2 + c * x ^ 4 = a * (1 + 2 * c * x ^ 2 * b⁻¹) ^ 2 := by
    have hv0 : c = ((-1) * b ^ 2) / ((-4) * a) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : 1 + 2 * c * x ^ 2 * b⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ 2 + c * x ^ 4) = (Real.log (a) + (2 * Real.log (1 + 2 * c * x ^ 2 * b⁻¹))) := by
    rw [e0]
    exact ((Real.log_mul c3 (pow_ne_zero 2 v2)).trans (congrArg₂ (· + ·) rfl (log_pow_of (n := 2) (c := 2) (by norm_num) rfl)))
  have k0 : 0 < a := ((pos_iff_pos_of_mul_pos (e0 ▸ hQ0)).2 (by positivity))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((p) * Real.log (a)) * |1 + 2 * c * x ^ 2 * b⁻¹| ^ (2 * p) = (a + b * x ^ 2 + c * x ^ 4) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (1) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (1) * core)
      | (rw [← core]; ring)

end OSR.Rubi.S1_2_2_1
