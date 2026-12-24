module

public import OSR.Rubi.C1.S1_1_2_3.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.1.2.3: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule1_corrected_v2fractional_real : CRule.HoldsFX rule1_corrected.heads rule1_corrected .real := by
  refine ⟨by simp [Supported, rule1_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule1_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "b" = b, env "n" = n, env "p" = p, env "d" = d, env "q" = q at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  generalize (Interp.real.withExt E).ext.fn "k1" [q] = k1 at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  clear hc
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  obtain ⟨s0, hs0⟩ := rpow_near (q := fun x => b * x ^ n) (p := p) (t := t)
    (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M0)))) (by assumption)
  obtain ⟨s1, hs1⟩ := rpow_near (q := fun x => d * x ^ n) (p := q) (t := t)
    (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_defined M0)))) (by assumption)
  refine ⟨s0 * s1 * Real.exp ((p) * Real.log (b) + (q) * Real.log (d)), ?_⟩
  filter_upwards [hs0, hs1] with x ⟨hQ0, r0⟩ ⟨hQ1, r1⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have e0 : b * x ^ n = b * x ^ n := rfl
  have v1 : b ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (b * x ^ n) = (Real.log (b) + (n * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul v1 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((n) * ·) rfl))))
  have e1 : d * x ^ n = d * x ^ n := rfl
  have v2 : d ≠ 0 := by
    intro h0; have h1 := hQ1; rw [e1] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l1 : Real.log (d * x ^ n) = (Real.log (d) + (n * Real.log (x))) := by
    rw [e1]
    exact ((Real.log_mul v2 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((n) * ·) rfl))))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact .inl hQ1
      | exact hQ0.le
      | exact hQ1.le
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
      | exact .inl hQ1
      | exact hQ0.le
      | exact hQ1.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have core : (|b * x ^ n| ^ p * |d * x ^ n| ^ q * (|x| ^ (n * p + n * q))⁻¹) = Real.exp ((p) * Real.log (b) + (q) * Real.log (d)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp hQ1, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0, l1]
      first | done | (congr 1; ring)
    rw [r0, r1]
    first
      | linear_combination (s0 * s1) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log (b) + (q) * Real.log (d)) * |x| ^ (n * p + n * q) = |b * x ^ n| ^ p * |d * x ^ n| ^ q := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp hQ1, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0, l1]
      first | done | (congr 1; ring)
    rw [r0, r1]
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (s0 * s1)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (s0 * s1)) * core)
      | (rw [← core]; ring)

theorem rule9_corrected_fractional_real : rule9_corrected.HoldsF .real := by
  refine Laws.real.same_integral (by decide) fun env hc x hF => ?_
  simp only [rule9_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, true_and, and_true] at hF ⊢
  obtain ⟨h1, h2⟩ := hF
  have e : a * c + b * d * x ^ 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by linear_combination (-x ^ 2) * hc
  rw [e]
  rcases h1 with h1 | ⟨h1, k, rfl⟩
  · rcases h2 with h2 | ⟨h2, k, rfl⟩
    · exact ⟨.inl (mul_pos h1 h2), Real.mul_rpow h1.le h2.le⟩
    · simp only [Real.rpow_intCast, mul_zpow, and_true]
      exact .inr ⟨mul_ne_zero h1.ne' h2, k, rfl⟩
  · simp only [Real.rpow_intCast, mul_zpow, and_true]
    exact .inr ⟨mul_ne_zero h1 (ne_zero_of_defined h2), k, rfl⟩

end OSR.Rubi.S1_1_2_3
