module

public import OSR.Rubi.C1.S1_3_1.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.3.1: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule3_corrected_fractional_real : rule3_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule3_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp ((p) * Real.log ((27 * a ^ 2)⁻¹)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + b * x + d * x ^ 3 :=
    RealRule.pos_of_not_int (p := p) c1 (by assumption)
  have e0 : a + b * x + d * x ^ 3 = (27 * a ^ 2)⁻¹ * ((3 * a + (-1) * b * x) * (3 * a + 2 * b * x) ^ 2) := by
    have hv0 : d = ((-4) * b ^ 3) / (27 * a ^ 2) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) (pow_ne_zero 2 c2)))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : 3 * a + (-1) * b * x ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v2 : 3 * a + 2 * b * x ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v3 : (27 * a ^ 2)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x + d * x ^ 3) = (Real.log ((27 * a ^ 2)⁻¹) + (Real.log (3 * a + (-1) * b * x) + (2 * Real.log (3 * a + 2 * b * x)))) := by
    rw [e0]
    exact ((Real.log_mul v3 (mul_ne_zero v1 (pow_ne_zero 2 v2))).trans (congrArg₂ (· + ·) rfl ((Real.log_mul v1 (pow_ne_zero 2 v2)).trans (congrArg₂ (· + ·) rfl (log_pow_of (n := 2) (c := 2) (by norm_num) rfl)))))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v1, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((p) * Real.log ((27 * a ^ 2)⁻¹)) * (|3 * a + (-1) * b * x| ^ p * |3 * a + 2 * b * x| ^ (2 * p)) = (a + b * x + d * x ^ 3) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v1, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (1) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (1) * core)
      | (rw [← core]; ring)

theorem rule13_corrected_fractional_real : rule13_corrected.HoldsF .real := by
  refine (Laws.real).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule13_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp ((p) * Real.log ((27 * a ^ 2)⁻¹)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + b * x + d * x ^ 3 :=
    RealRule.pos_of_not_int (p := p) c1 (by assumption)
  have e0 : a + b * x + d * x ^ 3 = (27 * a ^ 2)⁻¹ * ((3 * a + (-1) * b * x) * (3 * a + 2 * b * x) ^ 2) := by
    have hv0 : d = ((-4) * b ^ 3) / (27 * a ^ 2) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) (pow_ne_zero 2 c2)))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : 3 * a + (-1) * b * x ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v2 : 3 * a + 2 * b * x ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v3 : (27 * a ^ 2)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x + d * x ^ 3) = (Real.log ((27 * a ^ 2)⁻¹) + (Real.log (3 * a + (-1) * b * x) + (2 * Real.log (3 * a + 2 * b * x)))) := by
    rw [e0]
    exact ((Real.log_mul v3 (mul_ne_zero v1 (pow_ne_zero 2 v2))).trans (congrArg₂ (· + ·) rfl ((Real.log_mul v1 (pow_ne_zero 2 v2)).trans (congrArg₂ (· + ·) rfl (log_pow_of (n := 2) (c := 2) (by norm_num) rfl)))))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v1, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((p) * Real.log ((27 * a ^ 2)⁻¹)) * (|3 * a + (-1) * b * x| ^ p * |3 * a + 2 * b * x| ^ (2 * p)) = (a + b * x + d * x ^ 3) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v1, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((e + f * x) ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((e + f * x) ^ m) * core)
      | (rw [← core]; ring)

end OSR.Rubi.S1_3_1
