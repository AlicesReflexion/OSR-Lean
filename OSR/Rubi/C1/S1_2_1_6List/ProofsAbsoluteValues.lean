module

public import OSR.Rubi.C1.S1_2_1_6List.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.2.1.6: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_2_1_6List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem listRule3_corrected_v2fractional_real : CRule.HoldsFX listRule3_corrected.heads listRule3_corrected .real := by
  refine ⟨by simp [Supported, listRule3_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [listRule3_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "g" = g, env "h" = h₀, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1⟩ := hc
  try casesm* _ ∧ _
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a + b * x + c * x ^ 2) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add (continuousAt_const.mul (continuousAt_id.pow 2))) (by assumption)
  refine ⟨s0 * Real.exp ((p) * Real.log ((4 * c)⁻¹)), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have e0 : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * (b + 2 * c * x) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c1))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : b + 2 * c * x ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v2 : (4 * c)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x + c * x ^ 2) = (Real.log ((4 * c)⁻¹) + (2 * Real.log (b + 2 * c * x))) := by
    rw [e0]
    exact ((Real.log_mul v2 (pow_ne_zero 2 v1)).trans (congrArg₂ (· + ·) rfl (log_pow_of (n := 2) (c := 2) (by norm_num) rfl)))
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
  · have core : (|a + b * x + c * x ^ 2| ^ p * (|b + 2 * c * x| ^ (2 * p))⁻¹) = Real.exp ((p) * Real.log ((4 * c)⁻¹)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log ((4 * c)⁻¹)) * |b + 2 * c * x| ^ (2 * p) = |a + b * x + c * x ^ 2| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination ((g + h₀ * x) ^ m * (d + e * x + f * x ^ 2) ^ q * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((g + h₀ * x) ^ m * (d + e * x + f * x ^ 2) ^ q * (s0)) * core)
      | (rw [← core]; ring)

theorem listRule4_corrected_v2fractional_real : CRule.HoldsFX listRule4_corrected.heads listRule4_corrected .real := by
  refine ⟨by simp [Supported, listRule4_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [listRule4_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "g" = g, env "h" = h₀, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "f" = f, env "q" = q at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1⟩ := hc
  try casesm* _ ∧ _
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => a + b * x + c * x ^ 2) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add (continuousAt_const.mul (continuousAt_id.pow 2))) (by assumption)
  refine ⟨s0 * Real.exp ((p) * Real.log ((4 * c)⁻¹)), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have e0 : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * (b + 2 * c * x) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c1))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : b + 2 * c * x ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v2 : (4 * c)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x + c * x ^ 2) = (Real.log ((4 * c)⁻¹) + (2 * Real.log (b + 2 * c * x))) := by
    rw [e0]
    exact ((Real.log_mul v2 (pow_ne_zero 2 v1)).trans (congrArg₂ (· + ·) rfl (log_pow_of (n := 2) (c := 2) (by norm_num) rfl)))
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
  · have core : (|a + b * x + c * x ^ 2| ^ p * (|b + 2 * c * x| ^ (2 * p))⁻¹) = Real.exp ((p) * Real.log ((4 * c)⁻¹)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log ((4 * c)⁻¹)) * |b + 2 * c * x| ^ (2 * p) = |a + b * x + c * x ^ 2| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination ((g + h₀ * x) ^ m * (d + f * x ^ 2) ^ q * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((g + h₀ * x) ^ m * (d + f * x ^ 2) ^ q * (s0)) * core)
      | (rw [← core]; ring)

end OSR.Rubi.S1_2_1_6List
