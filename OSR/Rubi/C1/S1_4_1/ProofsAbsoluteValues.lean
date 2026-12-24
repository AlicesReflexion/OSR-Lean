module

public import OSR.Rubi.C1.S1_4_1.StatedAbsoluteValues
public import OSR.Toolkit.NestedAbsolutePowers

@[expose] public section

/-!
# Rubi section 1.4.1: a locally constant factor of a nested power, with absolute values
-/

namespace OSR.Rubi.S1_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule48_normalized_corrected_v2fractional_real : CRule.HoldsFX rule48_normalized_corrected.heads rule48_normalized_corrected .real := by
  refine ⟨by simp [Supported, rule48_normalized_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule48_normalized_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "q" = q, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have D0 : 0 < d * (a + b * t) ∨ d * (a + b * t) ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D1 : 0 < c * (d * (a + b * t)) ^ q ∨ c * (d * (a + b * t)) ^ q ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x) t := (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have N0 : a + b * t ≠ 0 := right_ne_zero_of_mul (ne_zero_of_defined D0)
  obtain ⟨κ, hκ⟩ : NearMultiple (fun x : ℝ => (c * (d * (a + b * x)) ^ q) ^ p) (fun x => (|a + b * x| ^ q) ^ p) t :=
    (((NearMultiple.abs C0 N0).const_mul d).rpow D0 |>.const_mul c |>.rpow D1)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x| ^ q) ^ p = |a + b * x| ^ (p * q) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((Interp.real.withExt E).ext.fn "u" [x])) * hf

theorem rule49_normalized_corrected_v2fractional_real : CRule.HoldsFX rule49_normalized_corrected.heads rule49_normalized_corrected .real := by
  refine ⟨by simp [Supported, rule49_normalized_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule49_normalized_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "q" = q, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have D0 : 0 < a + b * t ∨ a + b * t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have D1 : 0 < d * (a + b * t) ^ n ∨ d * (a + b * t) ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D2 : 0 < c * (d * (a + b * t) ^ n) ^ q ∨ c * (d * (a + b * t) ^ n) ^ q ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x) t := (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have N0 : a + b * t ≠ 0 := ne_zero_of_defined D0
  obtain ⟨κ, hκ⟩ : NearMultiple (fun x : ℝ => (c * (d * (a + b * x) ^ n) ^ q) ^ p) (fun x => ((|a + b * x| ^ n) ^ q) ^ p) t :=
    (((NearMultiple.abs C0 N0).rpow D0 |>.const_mul d).rpow D1 |>.const_mul c |>.rpow D2)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : ((|a + b * x| ^ n) ^ q) ^ p = |a + b * x| ^ (n * p * q) := by
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((Interp.real.withExt E).ext.fn "u" [x])) * hf

theorem rule50_normalized_corrected_v2fractional_real : CRule.HoldsFX rule50_normalized_corrected.heads rule50_normalized_corrected .real := by
  refine ⟨by simp [Supported, rule50_normalized_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule50_normalized_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "q" = q, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have T0 : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have ht0 := ne_zero_of_defined T0
  have D0 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D1 : 0 < c * (a + b * t ^ n) ^ q ∨ c * (a + b * t ^ n) ^ q ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N0 : a + b * t ^ n ≠ 0 := ne_zero_of_defined D0
  obtain ⟨κ, hκ⟩ : NearMultiple (fun x : ℝ => (c * (a + b * x ^ n) ^ q) ^ p) (fun x => (|a + b * x ^ n| ^ q) ^ p) t :=
    ((NearMultiple.abs C0 N0).rpow D0 |>.const_mul c |>.rpow D1)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x ^ n| ^ q) ^ p = |a + b * x ^ n| ^ (p * q) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((Interp.real.withExt E).ext.fn "u" [x])) * hf

theorem rule51_normalized_corrected_v2fractional_real : CRule.HoldsFX rule51_normalized_corrected.heads rule51_normalized_corrected .real := by
  refine ⟨by simp [Supported, rule51_normalized_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule51_normalized_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "q" = q, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have T0 : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have ht0 := ne_zero_of_defined T0
  have D0 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D1 : 0 < c * (a + b * t ^ n) ^ q ∨ c * (a + b * t ^ n) ^ q ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => 1 + b * x ^ n * a⁻¹) t := (continuousAt_const.add ((continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))).mul continuousAt_const))
  have N0 : 1 + b * t ^ n * a⁻¹ ≠ 0 := fun h => ne_zero_of_defined D0 (by
    have h1 : a + b * t ^ n = a * (1 + b * t ^ n * a⁻¹) := by field_simp
    rw [h1, h, mul_zero])
  have h0 : NearMultiple (fun x : ℝ => a + b * x ^ n) (fun x => |1 + b * x ^ n * a⁻¹|) t := by
    have h := (NearMultiple.abs C0 N0).const_mul a
    refine h.imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, ?_⟩
    rw [← hx.2]; field_simp
  obtain ⟨κ, hκ⟩ : NearMultiple (fun x : ℝ => (c * (a + b * x ^ n) ^ q) ^ p) (fun x => (|1 + b * x ^ n * a⁻¹| ^ q) ^ p) t :=
    (h0.rpow D0 |>.const_mul c |>.rpow D1)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|1 + b * x ^ n * a⁻¹| ^ q) ^ p = |1 + b * x ^ n * a⁻¹| ^ (p * q) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((Interp.real.withExt E).ext.fn "u" [x])) * hf

theorem rule67_corrected_v2fractional_real : CRule.HoldsFX rule67_corrected.heads rule67_corrected .real := by
  refine ⟨by simp [Supported, rule67_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule67_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "q" = q, env "c" = c, env "d" = d, env "r" = r, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have T0 : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have ht0 := ne_zero_of_defined T0
  have D0 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D1 : 0 < c + d * t ^ n ∨ c + d * t ^ n ≠ 0 ∧ ∃ k : ℤ, r = k := by assumption
  have D2 : 0 < e * (a + b * t ^ n) ^ q * (c + d * t ^ n) ^ r ∨ e * (a + b * t ^ n) ^ q * (c + d * t ^ n) ^ r ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N0 : a + b * t ^ n ≠ 0 := ne_zero_of_defined D0
  have C1 : ContinuousAt (fun x : ℝ => c + d * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N1 : c + d * t ^ n ≠ 0 := ne_zero_of_defined D1
  obtain ⟨κ, hκ⟩ : NearMultiple (fun x : ℝ => (e * (a + b * x ^ n) ^ q * (c + d * x ^ n) ^ r) ^ p) (fun x => (|a + b * x ^ n| ^ q * |c + d * x ^ n| ^ r) ^ p) t :=
    ((((NearMultiple.abs C0 N0).rpow D0).const_mul e).mul ((NearMultiple.abs C1 N1).rpow D1) |>.rpow D2)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x ^ n| ^ q * |c + d * x ^ n| ^ r) ^ p = |a + b * x ^ n| ^ (p * q) * |c + d * x ^ n| ^ (p * r) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have p1 := abs_pos.2 n1
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((Interp.real.withExt E).ext.fn "u" [x])) * hf

theorem rule77_corrected_v2fractional_real : CRule.HoldsFX rule77_corrected.heads rule77_corrected .real := by
  refine ⟨by simp [Supported, rule77_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule77_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "r" = r, env "p" = p, env "f" = f, env "c" = c, env "d" = d, env "s" = s, env "q" = q at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have T0 : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have ht0 := ne_zero_of_defined T0
  have D0 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, r = k := by assumption
  have D1 : 0 < e * (a + b * t ^ n) ^ r ∨ e * (a + b * t ^ n) ^ r ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have D2 : 0 < c + d * t ^ n ∨ c + d * t ^ n ≠ 0 ∧ ∃ k : ℤ, s = k := by assumption
  have D3 : 0 < f * (c + d * t ^ n) ^ s ∨ f * (c + d * t ^ n) ^ s ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N0 : a + b * t ^ n ≠ 0 := ne_zero_of_defined D0
  have C1 : ContinuousAt (fun x : ℝ => c + d * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N1 : c + d * t ^ n ≠ 0 := ne_zero_of_defined D2
  obtain ⟨κ, hκ⟩ : NearMultiple (fun x : ℝ => (e * (a + b * x ^ n) ^ r) ^ p * (f * (c + d * x ^ n) ^ s) ^ q) (fun x => (|a + b * x ^ n| ^ r) ^ p * (|c + d * x ^ n| ^ s) ^ q) t :=
    (((NearMultiple.abs C0 N0).rpow D0 |>.const_mul e |>.rpow D1).mul ((NearMultiple.abs C1 N1).rpow D2 |>.const_mul f |>.rpow D3))
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x ^ n| ^ r) ^ p * (|c + d * x ^ n| ^ s) ^ q = |a + b * x ^ n| ^ (p * r) * |c + d * x ^ n| ^ (q * s) := by
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have p1 := abs_pos.2 n1
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((Interp.real.withExt E).ext.fn "u" [x])) * hf

end OSR.Rubi.S1_4_1
