module

public import OSR.Rubi.C1.S1_1_2_12.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.1.2.12: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_1_2_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule9_corrected_v2fractional_real : CRule.HoldsFX rule9_corrected.heads rule9_corrected .real := by
  refine ⟨by simp [Supported, rule9_corrected.heads, Heads.polyQ], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule9_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  generalize (Interp.real.withExt E).ext.fn "k" [p] = k at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have w2 : d + e * x ≠ 0 := ne_zero_of_defined (by assumption)
  have hQ0 : 0 < a + c * x ^ 2 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    have hv0 : a = ((-1) * c * d ^ 2) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ 2) = (Real.log (d + e * x) + Real.log (a * d⁻¹ + c * x * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w2 v3).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x| ^ p * |a * d⁻¹ + c * x * e⁻¹| ^ p) = (a + c * x ^ 2) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((d + e * x) ^ m * ((Interp.real.withExt E).ext.fn "Pq" [x])) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x) ^ m * ((Interp.real.withExt E).ext.fn "Pq" [x])) * core)
      | (rw [← core]; ring)

end OSR.Rubi.S1_1_2_12
