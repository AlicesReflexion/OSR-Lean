module

public import OSR.Rubi.C1.S1_1_1_1.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.1.1.1: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_1_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule29_corrected_fractional_real : rule29_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule29_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "a" = a, env "n" = n, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc ⊢
  have c0 := hc
  refine ⟨Real.exp ((p) * Real.log (a)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have hQ0 : 0 < a * x ^ n :=
    RealRule.pos_of_not_int (p := p) c0 (by assumption)
  have e0 : a * x ^ n = a * x ^ n := rfl
  have v1 : a ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a * x ^ n) = (Real.log (a) + (n * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul v1 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((n) * ·) rfl))))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((p) * Real.log (a)) * |x| ^ (n * p) = (a * x ^ n) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m) * core)
      | (rw [← core]; ring)

theorem rule34_corrected_fractional_real : rule34_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule34_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "u" = u, env "a" = a, env "m" = m, env "b" = b, env "i" = i, env "p" = p, env "c" = c, env "j" = j, env "q" = q, env "d" = d, env "k" = k, env "r" = r at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp (((-1) * (i * p) + (-1) * (j * q) + (-1) * (k * r)) * Real.log (a) + (p) * Real.log (b) + (q) * Real.log (c) + (r) * Real.log (d)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, j = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, k = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, i = κ := by assumption
  have m0n : x ^ j ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ k ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ i ≠ 0 := rpow_ne_zero_of_defined m2
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have w1 : a * x ≠ 0 := ne_zero_of_defined (by assumption)
  have hQ0 : 0 < b * x ^ i :=
    RealRule.pos_of_not_int (p := p) c0 (by assumption)
  have e0 : b * x ^ i = b * x ^ i := rfl
  have v2 : b ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (b * x ^ i) = (Real.log (b) + (i * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul v2 (rpow_ne_zero_of_defined m2)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m2).trans (congrArg ((i) * ·) rfl))))
  have hQ1 : 0 < c * x ^ j :=
    RealRule.pos_of_not_int (p := q) c1 (by assumption)
  have e1 : c * x ^ j = c * x ^ j := rfl
  have v3 : c ≠ 0 := by
    intro h0; have h1 := hQ1.ne'; rw [e1] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l1 : Real.log (c * x ^ j) = (Real.log (c) + (j * Real.log (x))) := by
    rw [e1]
    exact ((Real.log_mul v3 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((j) * ·) rfl))))
  have hQ2 : 0 < d * x ^ k :=
    RealRule.pos_of_not_int (p := r) c2 (by assumption)
  have e2 : d * x ^ k = d * x ^ k := rfl
  have v4 : d ≠ 0 := by
    intro h0; have h1 := hQ2.ne'; rw [e2] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l2 : Real.log (d * x ^ k) = (Real.log (d) + (k * Real.log (x))) := by
    rw [e2]
    exact ((Real.log_mul v4 (rpow_ne_zero_of_defined m1)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m1).trans (congrArg ((k) * ·) rfl))))
  have la0 : Real.log (a * x) = Real.log (a) + Real.log x :=
    Real.log_mul (left_ne_zero_of_mul w1) (right_ne_zero_of_mul w1)
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact .inl hQ1
      | exact .inl hQ2
      | exact hQ0.le
      | exact hQ1.le
      | exact hQ2.le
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
      | exact .inl hQ2
      | exact hQ0.le
      | exact hQ1.le
      | exact hQ2.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, Real.rpow_def_of_pos hQ2, abs_rpow_eq_exp w1, ← Real.exp_neg, ← Real.exp_add, l0, l1, l2, la0]
    first | done | (congr 1; ring)
  · have core : Real.exp (((-1) * (i * p) + (-1) * (j * q) + (-1) * (k * r)) * Real.log (a) + (p) * Real.log (b) + (q) * Real.log (c) + (r) * Real.log (d)) * |a * x| ^ (i * p + j * q + k * r) = (b * x ^ i) ^ p * (c * x ^ j) ^ q * (d * x ^ k) ^ r := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, Real.rpow_def_of_pos hQ2, abs_rpow_eq_exp w1, ← Real.exp_neg, ← Real.exp_add, l0, l1, l2, la0]
      first | done | (congr 1; ring)
    first
      | linear_combination (u * (a * x) ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (u * (a * x) ^ m) * core)
      | (rw [← core]; ring)

theorem rule35_corrected_fractional_real : rule35_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule35_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "u" = u, env "a" = a, env "m" = m, env "b" = b, env "i" = i, env "p" = p, env "c" = c, env "j" = j, env "q" = q at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1⟩ := hc
  refine ⟨Real.exp (((-1) * (i * p) + (-1) * (j * q)) * Real.log (a) + (p) * Real.log (b) + (q) * Real.log (c)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, j = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, i = κ := by assumption
  have m0n : x ^ j ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ i ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have w1 : a * x ≠ 0 := ne_zero_of_defined (by assumption)
  have hQ0 : 0 < b * x ^ i :=
    RealRule.pos_of_not_int (p := p) c0 (by assumption)
  have e0 : b * x ^ i = b * x ^ i := rfl
  have v2 : b ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (b * x ^ i) = (Real.log (b) + (i * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul v2 (rpow_ne_zero_of_defined m1)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m1).trans (congrArg ((i) * ·) rfl))))
  have hQ1 : 0 < c * x ^ j :=
    RealRule.pos_of_not_int (p := q) c1 (by assumption)
  have e1 : c * x ^ j = c * x ^ j := rfl
  have v3 : c ≠ 0 := by
    intro h0; have h1 := hQ1.ne'; rw [e1] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l1 : Real.log (c * x ^ j) = (Real.log (c) + (j * Real.log (x))) := by
    rw [e1]
    exact ((Real.log_mul v3 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((j) * ·) rfl))))
  have la0 : Real.log (a * x) = Real.log (a) + Real.log x :=
    Real.log_mul (left_ne_zero_of_mul w1) (right_ne_zero_of_mul w1)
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, abs_rpow_eq_exp w1, ← Real.exp_neg, ← Real.exp_add, l0, l1, la0]
    first | done | (congr 1; ring)
  · have core : Real.exp (((-1) * (i * p) + (-1) * (j * q)) * Real.log (a) + (p) * Real.log (b) + (q) * Real.log (c)) * |a * x| ^ (i * p + j * q) = (b * x ^ i) ^ p * (c * x ^ j) ^ q := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, abs_rpow_eq_exp w1, ← Real.exp_neg, ← Real.exp_add, l0, l1, la0]
      first | done | (congr 1; ring)
    first
      | linear_combination (u * (a * x) ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (u * (a * x) ^ m) * core)
      | (rw [← core]; ring)

theorem rule36_corrected_v2fractional_real : CRule.HoldsFX rule36_corrected.heads rule36_corrected .real := by
  refine ⟨by simp [Supported, rule36_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule36_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "m" = m, env "b" = b, env "i" = i, env "p" = p at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow, realWith_powDefined, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  refine ⟨Real.exp (((-1) * (i * p)) * Real.log (a) + (p) * Real.log (b)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, i = κ := by assumption
  have m0n : x ^ i ≠ 0 := rpow_ne_zero_of_defined m0
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have w3 : a * x ≠ 0 := ne_zero_of_defined (by assumption)
  have hQ0 : 0 < b * x ^ i :=
    RealRule.pos_of_not_int (p := p) c1 (by assumption)
  have e0 : b * x ^ i = b * x ^ i := rfl
  have l0 : Real.log (b * x ^ i) = (Real.log (b) + (i * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul c2 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((i) * ·) rfl))))
  have la0 : Real.log (a * x) = Real.log (a) + Real.log x :=
    Real.log_mul (left_ne_zero_of_mul w3) (right_ne_zero_of_mul w3)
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c2, abs_rpow_eq_exp c3, abs_rpow_eq_exp w3, ← Real.exp_neg, ← Real.exp_add, l0, la0]
    first | done | (congr 1; ring)
  · have core : Real.exp (((-1) * (i * p)) * Real.log (a) + (p) * Real.log (b)) * |a * x| ^ (i * p) = (b * x ^ i) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c2, abs_rpow_eq_exp c3, abs_rpow_eq_exp w3, ← Real.exp_neg, ← Real.exp_add, l0, la0]
      first | done | (congr 1; ring)
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (a * x) ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "u" [x]) * (a * x) ^ m) * core)
      | (rw [← core]; ring)

theorem rule38_corrected_fractional_real : rule38_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule38_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "u" = u, env "a" = a, env "m" = m, env "p" = p, env "b" = b, env "n" = n, env "q" = q, env "c" = c, env "k" = k, env "r" = r at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp ((p) * Real.log (a) + (q) * Real.log (b) + (r) * Real.log (c)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, k = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ k ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m2
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have hQ0 : 0 < a * x ^ m :=
    RealRule.pos_of_not_int (p := p) c0 (by assumption)
  have e0 : a * x ^ m = a * x ^ m := rfl
  have v1 : a ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a * x ^ m) = (Real.log (a) + (m * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul v1 (rpow_ne_zero_of_defined m2)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m2).trans (congrArg ((m) * ·) rfl))))
  have hQ1 : 0 < b * x ^ n :=
    RealRule.pos_of_not_int (p := q) c1 (by assumption)
  have e1 : b * x ^ n = b * x ^ n := rfl
  have v2 : b ≠ 0 := by
    intro h0; have h1 := hQ1.ne'; rw [e1] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l1 : Real.log (b * x ^ n) = (Real.log (b) + (n * Real.log (x))) := by
    rw [e1]
    exact ((Real.log_mul v2 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((n) * ·) rfl))))
  have hQ2 : 0 < c * x ^ k :=
    RealRule.pos_of_not_int (p := r) c2 (by assumption)
  have e2 : c * x ^ k = c * x ^ k := rfl
  have v3 : c ≠ 0 := by
    intro h0; have h1 := hQ2.ne'; rw [e2] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l2 : Real.log (c * x ^ k) = (Real.log (c) + (k * Real.log (x))) := by
    rw [e2]
    exact ((Real.log_mul v3 (rpow_ne_zero_of_defined m1)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m1).trans (congrArg ((k) * ·) rfl))))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact .inl hQ1
      | exact .inl hQ2
      | exact hQ0.le
      | exact hQ1.le
      | exact hQ2.le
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
      | exact .inl hQ2
      | exact hQ0.le
      | exact hQ1.le
      | exact hQ2.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, Real.rpow_def_of_pos hQ2, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0, l1, l2]
    first | done | (congr 1; ring)
  · have core : Real.exp ((p) * Real.log (a) + (q) * Real.log (b) + (r) * Real.log (c)) * |x| ^ (k * r + m * p + n * q) = (a * x ^ m) ^ p * (b * x ^ n) ^ q * (c * x ^ k) ^ r := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, Real.rpow_def_of_pos hQ2, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0, l1, l2]
      first | done | (congr 1; ring)
    first
      | linear_combination (u) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (u) * core)
      | (rw [← core]; ring)

theorem rule39_corrected_v2fractional_real : CRule.HoldsFX rule39_corrected.heads rule39_corrected .real := by
  refine ⟨by simp [Supported, rule39_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule39_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "m" = m, env "p" = p, env "b" = b, env "n" = n, env "q" = q at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  generalize (Interp.real.withExt E).ext.fn "k1" [q] = k1 at *
  simp only [realWith_pow, realWith_powDefined, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc
  refine ⟨Real.exp ((p) * Real.log (a) + (q) * Real.log (b)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have hQ0 : 0 < a * x ^ m :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a * x ^ m = a * x ^ m := rfl
  have l0 : Real.log (a * x ^ m) = (Real.log (a) + (m * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul c4 (rpow_ne_zero_of_defined m1)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m1).trans (congrArg ((m) * ·) rfl))))
  have hQ1 : 0 < b * x ^ n :=
    RealRule.pos_of_not_int (p := q) c3 (by assumption)
  have e1 : b * x ^ n = b * x ^ n := rfl
  have l1 : Real.log (b * x ^ n) = (Real.log (b) + (n * Real.log (x))) := by
    rw [e1]
    exact ((Real.log_mul c5 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((n) * ·) rfl))))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, abs_rpow_eq_exp c4, abs_rpow_eq_exp c5, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0, l1]
    first | done | (congr 1; ring)
  · have core : Real.exp ((p) * Real.log (a) + (q) * Real.log (b)) * |x| ^ (m * p + n * q) = (a * x ^ m) ^ p * (b * x ^ n) ^ q := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, abs_rpow_eq_exp c4, abs_rpow_eq_exp c5, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0, l1]
      first | done | (congr 1; ring)
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "u" [x])) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "u" [x])) * core)
      | (rw [← core]; ring)

theorem rule40_corrected_v2fractional_real : CRule.HoldsFX rule40_corrected.heads rule40_corrected .real := by
  refine ⟨by simp [Supported, rule40_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule40_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "n" = n, env "m" = m at *
  generalize (Interp.real.withExt E).ext.fn "k" [m] = k at *
  simp only [realWith_pow, realWith_powDefined, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp ((m) * Real.log (a)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have hQ0 : 0 < a * x ^ n :=
    RealRule.pos_of_not_int (p := m) c1 (by assumption)
  have e0 : a * x ^ n = a * x ^ n := rfl
  have l0 : Real.log (a * x ^ n) = (Real.log (a) + (n * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul c2 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((n) * ·) rfl))))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c2, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((m) * Real.log (a)) * |x| ^ (m * n) = (a * x ^ n) ^ m := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c2, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "u" [x])) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "u" [x])) * core)
      | (rw [← core]; ring)

end OSR.Rubi.S1_1_1_1
