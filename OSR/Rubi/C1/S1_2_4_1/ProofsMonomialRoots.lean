module

public import OSR.Rubi.C1.S1_2_4_1.StatedMonomialRoots
public import OSR.Toolkit.NestedAbsolutePowers
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-!
# Rubi section 1.2.4.1: a root of a product with a power of x, with absolute values
-/

namespace OSR.Rubi.S1_2_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule3_corrected_isolated (E : Ext ℝ) :
    ExcludedIsolatedF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule3_corrected.conditions rule3_corrected.body
      rule3_corrected.excluded := by
  refine (Laws.realWith E).isolated fun env hc t hF => ?_
  have hT := hF.self_of_nhds
  simp only [rule3_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  obtain ⟨-, hnq, habc⟩ := hc
  casesm* _ ∧ _
  have m0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, q = κ := by assumption
  have m1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have ht := ne_zero_of_defined m0
  have m2 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n + -1 * q = κ := by
    rcases m0 with h | ⟨h, k, rfl⟩
    · exact .inl h
    · rcases m1 with h' | ⟨-, l, rfl⟩
      · exact .inl h'
      · exact .inr ⟨h, l - k, by push_cast; ring⟩
  have near : ∀ᶠ x in 𝓝[≠] t, 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n + -1 * q = κ := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    rcases m2 with h | ⟨h, k⟩
    · exact (eventually_gt_nhds h).mono fun x hx => .inl hx
    · exact (eventually_ne_nhds h).mono fun x hx => .inr ⟨hx, k⟩
  have hd := Real.hasDerivAt_rpow_const (x := t) (p := n + -1 * q) (.inl ht)
  have hd0 : (n + -1 * q) * t ^ (n + -1 * q - 1) ≠ 0 := by
    have h1 := rpow_ne_zero_of_defined m2
    rw [Real.rpow_sub_one ht]
    exact mul_ne_zero hnq (div_ne_zero h1 ht)
  have key : ∀ᶠ y in 𝓝[≠] (t ^ (n + -1 * q)), a + b * y + c * y ^ 2 ≠ 0 := by
    by_cases hc0 : c = 0
    · by_cases hb0 : b = 0
      · have ha : a ≠ 0 := by simpa [hc0, hb0] using habc
        exact .of_forall fun y => by simpa [hc0, hb0] using ha
      · simpa [hc0] using eventually_ne_zero_linear a hb0 _
    · exact eventually_ne_zero_quadratic a b hc0 _
  filter_upwards [(hd.tendsto_nhdsNE hd0).eventually key, near] with x hx nx
  have h1 := (rpow_mul_of_defined nx 2).2
  push_cast at h1
  have hx0 := ne_zero_of_defined nx
  have m3 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * (n + -1 * q) = κ := by
    rcases nx with h | ⟨h, k, hk⟩
    · exact .inl h
    · exact .inr ⟨h, 2 * k, by rw [hk]; push_cast; ring⟩
  rw [h1]
  exact ⟨⟨nx, m3⟩, hx⟩

theorem rule3_corrected_v2fractional_real : CRule.HoldsFX rule3_corrected.heads rule3_corrected .real := by
  refine ⟨by simp [Supported, rule3_corrected.heads], fun E _ => ?_⟩
  refine ⟨rule3_corrected_isolated E, .away_one _ ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule3_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  obtain ⟨rfl, -, -⟩ := hc
  refine ⟨1, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hV : a + b * x ^ (n + -1 * q) + c * x ^ (2 * (n + -1 * q)) ≠ 0 := by assumption
  have hP0 : 0 ≤ a * x ^ q + b * x ^ n + c * x ^ (2 * n + -1 * q) := by assumption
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
  have hP : 0 < a * x ^ q + b * x ^ n + c * x ^ (2 * n + -1 * q) :=
    lt_of_le_of_ne hP0 (fac ▸ mul_ne_zero m0n hV).symm
  have hR := (Real.sqrt_pos.2 hP).ne'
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
  · rw [← e, mul_inv_cancel₀ hR]
  · rw [← e]; ring

end OSR.Rubi.S1_2_4_1
