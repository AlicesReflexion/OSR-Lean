module

public import OSR.Rubi.C1.S1_2_4_2.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.2.4.2: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_2_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule20_corrected_fractional_real : rule20_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule20_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, q = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m3 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n + (-1) * q = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ q ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m2
  have m3n : x ^ (2 * n + (-1) * q) ≠ 0 := rpow_ne_zero_of_defined m3
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := n + (-1) * q) m0 m1 (1) (-1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_combination (y := 2 * n + (-1) * q) m0 m1 (2) (-1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  obtain ⟨q2, q2e⟩ := rpow_combination (y := 2 * (n + (-1) * q)) m0 m1 (2) (-2) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q2e
  have hQ0 : 0 < a * x ^ q + b * x ^ n + c * x ^ (2 * n + (-1) * q) :=
    RealRule.pos_of_not_int (p := p) c1 (by assumption)
  have e0 : a * x ^ q + b * x ^ n + c * x ^ (2 * n + (-1) * q) = x ^ q * (a + b * x ^ (n + (-1) * q) + c * x ^ (2 * (n + (-1) * q))) := by
    simp only [q0e, q1e, q2e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : a + b * x ^ (n + (-1) * q) + c * x ^ (2 * (n + (-1) * q)) ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a * x ^ q + b * x ^ n + c * x ^ (2 * n + (-1) * q)) = ((q * Real.log (x)) + Real.log (a + b * x ^ (n + (-1) * q) + c * x ^ (2 * (n + (-1) * q)))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m1) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg ((q) * ·) rfl)) rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|x| ^ (p * q) * |a + b * x ^ (n + (-1) * q) + c * x ^ (2 * (n + (-1) * q))| ^ p) = (a * x ^ q + b * x ^ n + c * x ^ (2 * n + (-1) * q)) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m) * core)
      | (rw [← core]; ring)

theorem listRule4_corrected_fractional_real : listRule4_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t _ => ?_
  simp only [listRule4_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc ⊢
  have c0 := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, q = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m3 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n + (-1) * q = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ q ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m2
  have m3n : x ^ (2 * n + (-1) * q) ≠ 0 := rpow_ne_zero_of_defined m3
  have hx : x ≠ 0 := ne_zero_of_defined m0
  obtain ⟨q0, q0e⟩ := rpow_combination (y := n + (-1) * q) m0 m1 (1) (-1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_combination (y := 2 * n + (-1) * q) m0 m1 (2) (-1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  obtain ⟨q2, q2e⟩ := rpow_combination (y := 2 * (n + (-1) * q)) m0 m1 (2) (-2) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q2e
  have hQ0 : 0 < a * x ^ q + b * x ^ n + c * x ^ (2 * n + (-1) * q) := pos_of_sqrt (by
    first | assumption | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *))
  have e0 : a * x ^ q + b * x ^ n + c * x ^ (2 * n + (-1) * q) = x ^ q * (a + b * x ^ (n + (-1) * q) + c * x ^ (2 * (n + (-1) * q))) := by
    simp only [q0e, q1e, q2e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : a + b * x ^ (n + (-1) * q) + c * x ^ (2 * (n + (-1) * q)) ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a * x ^ q + b * x ^ n + c * x ^ (2 * n + (-1) * q)) = ((q * Real.log (x)) + Real.log (a + b * x ^ (n + (-1) * q) + c * x ^ (2 * (n + (-1) * q)))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m1) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg ((q) * ·) rfl)) rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|x| ^ ((-1) * 2⁻¹ * q) * (√|a + b * x ^ (n + (-1) * q) + c * x ^ (2 * (n + (-1) * q))|)⁻¹) = (√(a * x ^ q + b * x ^ n + c * x ^ (2 * n + (-1) * q)))⁻¹ := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m) * core)
      | (rw [← core]; ring)

end OSR.Rubi.S1_2_4_2
