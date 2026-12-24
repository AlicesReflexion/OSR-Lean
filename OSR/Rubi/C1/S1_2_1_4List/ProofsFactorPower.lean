module

public import OSR.Rubi.C1.S1_2_1_4List.StatedFactorPower
public import OSR.Toolkit.NestedAbsolutePowers
public import OSR.Toolkit.TwoLocalFactors
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-!
# Rubi section 1.2.1.4: the power of a multiple of x, with absolute values
-/

namespace OSR.Rubi.S1_2_1_4List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem listRule104_corrected_isolated {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" listRule104_corrected.conditions listRule104_corrected.body listRule104_corrected.excluded := by
  refine L.isolated fun env _ t hF => ?_
  have h1 := hF.self_of_nhds
  simp [listRule104_corrected, Dom, val] at h1
  have h2 : ∀ᶠ v in 𝓝[≠] t, env "d" + -(env "e") * v ≠ 0 := by
    by_cases he : env "e" = 0
    · refine .of_forall fun v => ?_
      simpa [he] using h1.2
    · exact eventually_ne_zero_linear _ (neg_ne_zero.2 he) t
  filter_upwards [h2] with v hv
  simpa [Dom, val] using hv

theorem listRule104_corrected_v2fractional_real : CRule.HoldsFX listRule104_corrected.heads listRule104_corrected .real := by
  refine ⟨by simp [Supported, listRule104_corrected.heads], fun E _ => ?_⟩
  refine ⟨listRule104_corrected_isolated (Laws.realWith E), .away_one _ ?_⟩
  refine (Laws.realWith E).reduction_value₂ (by decide) fun env hc t hT => ?_
  simp only [listRule104_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < g * t ∨ g * t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have N0 : t ≠ 0 := right_ne_zero_of_mul (ne_zero_of_defined D)
  have C0 : ContinuousAt (fun x : ℝ => x) t := continuousAt_id
  obtain ⟨κ, hκ⟩ := ((NearMultiple.abs C0 N0).const_mul g).rpow D
  refine ⟨d * κ, -e * κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have h1 : d + -1 * e * x ≠ 0 := by assumption
  have h2 : d + e * x ≠ 0 := by assumption
  have h3 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + -1 * e * x) * (d + e * x) by ring]
    exact mul_ne_zero h1 h2
  have h4 : (d + e * x)⁻¹ = (d + -1 * e * x) * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + -1 * e * x) * (d + e * x) by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ h1, one_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]
    linear_combination (-1 * e * κ) * mul_inv_cancel₀ hM.ne'
  · rw [hf, h4]
    ring

end OSR.Rubi.S1_2_1_4List
