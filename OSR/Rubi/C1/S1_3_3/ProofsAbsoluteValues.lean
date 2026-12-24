module

public import OSR.Rubi.C1.S1_3_3.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.3.3: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule21_corrected_v2fractional_real : CRule.HoldsFX rule21_corrected.heads rule21_corrected .real := by
  refine ⟨by simp [Supported, rule21_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule21_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "a" = a, env "r" = r, env "b" = b, env "s" = s, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  clear hc
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, r = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, s = κ := by assumption
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a * x ^ r + b * x ^ s) (p := p) (t := t)
    ((continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M0)))).add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, r = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, s = κ := by assumption
  have m0n : x ^ r ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ s ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := s + (-1) * r) m0 m1 (-1) (1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have e0 : a * x ^ r + b * x ^ s = x ^ r * (a + b * x ^ (s + (-1) * r)) := by
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : a + b * x ^ (s + (-1) * r) ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a * x ^ r + b * x ^ s) = ((r * Real.log (x)) + Real.log (a + b * x ^ (s + (-1) * r))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m0) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m0).trans (congrArg ((r) * ·) rfl)) rfl))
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
  · have core : (|a * x ^ r + b * x ^ s| ^ p * (|x| ^ (p * r) * |a + b * x ^ (s + (-1) * r)| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|x| ^ (p * r) * |a + b * x ^ (s + (-1) * r)| ^ p) = |a * x ^ r + b * x ^ s| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "Fx" [x]) * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "Fx" [x]) * (s0)) * core)
      | (rw [← core]; ring)

theorem rule22_corrected_v2fractional_real : CRule.HoldsFX rule22_corrected.heads rule22_corrected .real := by
  refine ⟨by simp [Supported, rule22_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc x₀ hT => ?_
  simp only [rule22_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "a" = a, env "r" = r, env "b" = b, env "s" = s, env "c" = c, env "t" = t, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  clear hc
  try casesm* _ ∧ _
  have M0 : 0 < x₀ ∨ x₀ ≠ 0 ∧ ∃ κ : ℤ, t = κ := by assumption
  have M1 : 0 < x₀ ∨ x₀ ≠ 0 ∧ ∃ κ : ℤ, r = κ := by assumption
  have M2 : 0 < x₀ ∨ x₀ ≠ 0 ∧ ∃ κ : ℤ, s = κ := by assumption
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a * x ^ r + b * x ^ s + c * x ^ t) (p := p) (t := x₀)
    (((continuousAt_const.mul (Real.continuousAt_rpow_const x₀ _ (.inl (ne_zero_of_defined M1)))).add (continuousAt_const.mul (Real.continuousAt_rpow_const x₀ _ (.inl (ne_zero_of_defined M2))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const x₀ _ (.inl (ne_zero_of_defined M0))))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, t = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, r = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, s = κ := by assumption
  have m0n : x ^ t ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ r ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ s ≠ 0 := rpow_ne_zero_of_defined m2
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := t + (-1) * r) m0 m1 (1) (-1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_combination (y := s + (-1) * r) m1 m2 (-1) (1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  have e0 : a * x ^ r + b * x ^ s + c * x ^ t = x ^ r * (a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r)) := by
    simp only [q0e, q1e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r) ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a * x ^ r + b * x ^ s + c * x ^ t) = ((r * Real.log (x)) + Real.log (a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m1) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg ((r) * ·) rfl)) rfl))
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
  · have core : (|a * x ^ r + b * x ^ s + c * x ^ t| ^ p * (|x| ^ (p * r) * |a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r)| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|x| ^ (p * r) * |a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r)| ^ p) = |a * x ^ r + b * x ^ s + c * x ^ t| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "Fx" [x]) * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "Fx" [x]) * (s0)) * core)
      | (rw [← core]; ring)

theorem rule23_corrected_v2fractional_real : CRule.HoldsFX rule23_corrected.heads rule23_corrected .real := by
  refine ⟨by simp [Supported, rule23_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc x₀ hT => ?_
  simp only [rule23_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "a" = a, env "r" = r, env "b" = b, env "s" = s, env "c" = c, env "t" = t, env "d" = d, env "q" = q, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  clear hc
  try casesm* _ ∧ _
  have M0 : 0 < x₀ ∨ x₀ ≠ 0 ∧ ∃ κ : ℤ, t = κ := by assumption
  have M1 : 0 < x₀ ∨ x₀ ≠ 0 ∧ ∃ κ : ℤ, r = κ := by assumption
  have M2 : 0 < x₀ ∨ x₀ ≠ 0 ∧ ∃ κ : ℤ, s = κ := by assumption
  have M3 : 0 < x₀ ∨ x₀ ≠ 0 ∧ ∃ κ : ℤ, q = κ := by assumption
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a * x ^ r + b * x ^ s + c * x ^ t + d * x ^ q) (p := p) (t := x₀)
    ((((continuousAt_const.mul (Real.continuousAt_rpow_const x₀ _ (.inl (ne_zero_of_defined M1)))).add (continuousAt_const.mul (Real.continuousAt_rpow_const x₀ _ (.inl (ne_zero_of_defined M2))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const x₀ _ (.inl (ne_zero_of_defined M0))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const x₀ _ (.inl (ne_zero_of_defined M3))))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, t = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, r = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, s = κ := by assumption
  have m3 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, q = κ := by assumption
  have m0n : x ^ t ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ r ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ s ≠ 0 := rpow_ne_zero_of_defined m2
  have m3n : x ^ q ≠ 0 := rpow_ne_zero_of_defined m3
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := s + (-1) * r) m1 m2 (-1) (1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_combination (y := q + (-1) * r) m1 m3 (-1) (1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  obtain ⟨q2, q2e⟩ := rpow_combination (y := t + (-1) * r) m0 m1 (1) (-1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q2e
  have e0 : a * x ^ r + b * x ^ s + c * x ^ t + d * x ^ q = x ^ r * (a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r) + d * x ^ (q + (-1) * r)) := by
    simp only [q0e, q1e, q2e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r) + d * x ^ (q + (-1) * r) ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a * x ^ r + b * x ^ s + c * x ^ t + d * x ^ q) = ((r * Real.log (x)) + Real.log (a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r) + d * x ^ (q + (-1) * r))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m1) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg ((r) * ·) rfl)) rfl))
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
  · have core : (|a * x ^ r + b * x ^ s + c * x ^ t + d * x ^ q| ^ p * (|x| ^ (p * r) * |a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r) + d * x ^ (q + (-1) * r)| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|x| ^ (p * r) * |a + b * x ^ (s + (-1) * r) + c * x ^ (t + (-1) * r) + d * x ^ (q + (-1) * r)| ^ p) = |a * x ^ r + b * x ^ s + c * x ^ t + d * x ^ q| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "Fx" [x]) * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "Fx" [x]) * (s0)) * core)
      | (rw [← core]; ring)

end OSR.Rubi.S1_3_3
