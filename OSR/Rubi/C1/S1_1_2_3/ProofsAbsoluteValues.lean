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
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule1_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "b" = b, env "n" = n, env "p" = p, env "d" = d, env "q" = q at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  generalize (Interp.real.withExt E).ext.fn "k1" [q] = k1 at *
  simp only [realWith_pow, realWith_powDefined, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc
  refine ⟨Real.exp ((p) * Real.log (b) + (q) * Real.log (d)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have hx : x ≠ 0 := ne_zero_of_defined m0
  have hQ0 : 0 < b * x ^ n :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : b * x ^ n = b * x ^ n := rfl
  have l0 : Real.log (b * x ^ n) = (Real.log (b) + (n * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul c4 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((n) * ·) rfl))))
  have hQ1 : 0 < d * x ^ n :=
    RealRule.pos_of_not_int (p := q) c3 (by assumption)
  have e1 : d * x ^ n = d * x ^ n := rfl
  have l1 : Real.log (d * x ^ n) = (Real.log (d) + (n * Real.log (x))) := by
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
  · have core : Real.exp ((p) * Real.log (b) + (q) * Real.log (d)) * |x| ^ (n * p + n * q) = (b * x ^ n) ^ p * (d * x ^ n) ^ q := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos hQ1, abs_rpow_eq_exp c4, abs_rpow_eq_exp c5, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0, l1]
      first | done | (congr 1; ring)
    first
      | linear_combination (((Interp.real.withExt E).ext.fn "u" [x])) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((Interp.real.withExt E).ext.fn "u" [x])) * core)
      | (rw [← core]; ring)

theorem rule9_corrected_v2fractional_real : CRule.HoldsFX rule9_corrected.heads rule9_corrected .real := by
  refine ⟨by simp [Supported, rule9_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule9_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow, realWith_powDefined, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < c + d * x ^ 2 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : c + d * x ^ 2 = (-1) * ((-1) * c + (-1) * d * x ^ 2) := by
    have hv0 : d = ((-1) * b * c) / (a) := by
      rw [eq_div_iff (c3)]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : (-1) * c + (-1) * d * x ^ 2 ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (c + d * x ^ 2) = (Real.log ((-1)) + Real.log ((-1) * c + (-1) * d * x ^ 2)) := by
    rw [e0]
    exact ((Real.log_mul (by norm_num) v1).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0, Real.log_neg_eq_log, Real.log_one, mul_zero]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * |(-1) * c + (-1) * d * x ^ 2| ^ p = (c + d * x ^ 2) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0, Real.log_neg_eq_log, Real.log_one, mul_zero]
      first | done | (congr 1; ring)
    first
      | linear_combination ((a + b * x ^ 2) ^ p) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((a + b * x ^ 2) ^ p) * core)
      | (rw [← core]; ring)

end OSR.Rubi.S1_1_2_3
