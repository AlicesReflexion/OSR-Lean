module

public import OSR.Rubi.C1.S1_2_4_4.StatedMonomialRoots
public import OSR.Toolkit.NestedAbsolutePowers

@[expose] public section

/-!
# Rubi section 1.2.4.4: a root of a product with a power of x, with absolute values
-/

namespace OSR.Rubi.S1_2_4_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule14_corrected_v2fractional_real : CRule.HoldsFX rule14_corrected.heads rule14_corrected .real := by
  refine ⟨by simp [Supported, rule14_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule14_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "j" = j, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨rfl, rfl⟩ := hc
  refine ⟨1, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(a * x ^ q + b * x ^ n + c * x ^ (2 * n + -1 * q)) ≠ 0 := by assumption
  have hP := pos_of_sqrt hR
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, q = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  obtain ⟨q0, q0e⟩ := rpow_combination (y := n + -1 * q) m0 m1 (-1) (1) (0) (by push_cast; ring)
  obtain ⟨q1, q1e⟩ := rpow_combination (y := 2 * n + -1 * q) m0 m1 (-1) (2) (0) (by push_cast; ring)
  obtain ⟨q2, q2e⟩ := rpow_combination (y := 2 * (n + -1 * q)) m0 m1 (-2) (2) (0) (by push_cast; ring)
  have m0n : x ^ q ≠ 0 := rpow_ne_zero_of_defined m0
  have fac : a * x ^ q + b * x ^ n + c * x ^ (2 * n + -1 * q) = x ^ q * (a + b * x ^ (n + -1 * q) + c * x ^ (2 * (n + -1 * q))) := by
    rw [q0e, q1e, q2e]
    simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg]
    field_simp
  have hw : |x ^ q| = |x| ^ q := by
    rcases m0 with h | ⟨-, k, rfl⟩
    · rw [abs_of_pos h, abs_of_pos (Real.rpow_pos_of_pos h _)]
    · rw [Real.rpow_intCast, Real.rpow_intCast, abs_zpow]
  have hv := hP.ne'
  rw [fac] at hv
  obtain ⟨n0, n1⟩ := mul_ne_zero_iff.1 hv
  have e : √(a * x ^ q + b * x ^ n + c * x ^ (2 * n + -1 * q)) = |x| ^ (q * 2⁻¹) * √|a + b * x ^ (n + -1 * q) + c * x ^ (2 * (n + -1 * q))| := by
    rw [← abs_of_pos hP, fac, abs_mul]
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow |x ^ q|, hw, ← Real.rpow_mul (abs_nonneg _), one_div]
  have hM : |x| ^ (q * 2⁻¹) * √|a + b * x ^ (n + -1 * q) + c * x ^ (2 * (n + -1 * q))| ≠ 0 := e ▸ hR
  have hx : 0 < |x| := abs_pos.2 (ne_zero_of_defined m0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · rw [e, mul_inv_cancel₀ hM]
  · rw [e]; ring

end OSR.Rubi.S1_2_4_4
