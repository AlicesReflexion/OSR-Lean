module

public import OSR.Rubi.C1.S1_2_2_2.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Rubi section 1.2.2.2: a locally constant factor, with absolute values
-/

namespace OSR.Rubi.S1_2_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem listRule7_corrected_v2fractional_real : CRule.HoldsFX listRule7_corrected.heads listRule7_corrected .real := by
  refine ⟨by simp [Supported, listRule7_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [listRule7_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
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
      | linear_combination ((d * x) ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d * x) ^ m) * core)
      | (rw [← core]; ring)

theorem rule13_corrected_fractional_real : rule13_corrected.HoldsF .real := by
  refine Laws.real.reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule13_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "m" = m, env "b" = b, env "c" = c, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined, true_and, and_true]
  refine ⟨(|d| ^ (2 * p))⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hm, hp⟩ := hF
  have hQ : b * x ^ 2 + c * x ^ 4 = x ^ 2 * (b + c * x ^ 2) := by ring
  rw [hQ] at hp
  have h0 : x ^ 2 * (b + c * x ^ 2) ≠ 0 := ne_zero_of_defined hp
  have hx : x ≠ 0 := fun h => h0 (by simp [h])
  have hR : b + c * x ^ 2 ≠ 0 := right_ne_zero_of_mul h0
  have hdx : 0 < |d * x| := abs_pos.2 (mul_ne_zero hc hx)
  have hRp : 0 < b + c * x ^ 2 ∨ b + c * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k :=
    hp.imp (fun h => (pos_iff_pos_of_mul_pos h).1 (by positivity)) fun h => ⟨hR, h.2⟩
  have key : (x ^ 2 * (b + c * x ^ 2)) ^ p = |x| ^ (2 * p) * (b + c * x ^ 2) ^ p := by
    have h2 : (x ^ 2 : ℝ) ^ p = |x| ^ (2 * p) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num
    rcases hRp with h | ⟨-, k, rfl⟩
    · rw [Real.mul_rpow (by positivity) h.le, h2]
    · rw [← h2, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  have hR0 : (b + c * x ^ 2) ^ p ≠ 0 := rpow_ne_zero_of_defined hRp
  have hd0 : |d| ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hc) _).ne'
  have hx0 : |x| ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hx) _).ne'
  have hmul : |d * x| ^ (2 * p) = |d| ^ (2 * p) * |x| ^ (2 * p) := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg d) (abs_nonneg x)]
  rw [hQ, key, hmul]
  refine ⟨⟨⟨hm, .inl hdx⟩, hRp⟩, ⟨hp, ⟨.inl hdx, hRp⟩, mul_ne_zero (mul_ne_zero hd0 hx0) hR0⟩, ?_, ?_⟩
  · field_simp
  · field_simp

end OSR.Rubi.S1_2_2_2
