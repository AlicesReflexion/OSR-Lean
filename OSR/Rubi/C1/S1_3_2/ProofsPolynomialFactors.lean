module

public import OSR.Rubi.C1.S1_3_2.StatedPolynomialFactors
public import OSR.Toolkit.NestedAbsolutePowers

@[expose] public section

/-!
# Rubi section 1.3.2: a polynomial without constant term, with absolute values
-/

namespace OSR.Rubi.S1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule1_corrected_v2fractional_real : CRule.HoldsFX rule1_corrected.heads rule1_corrected .real := by
  refine ⟨by simp [Supported, rule1_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule1_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 ∨ b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 ≠ 0 ∧ ∃ κ : ℤ, p = κ := by assumption
  have h1 := ne_zero_of_defined D
  have fac : ∀ x : ℝ, b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = 1 * ((x) * (b + c * x + d * x ^ 2 + e * x ^ 3)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨N0, N1⟩ := mul_ne_zero_iff.1 h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have C1 : ContinuousAt (fun x : ℝ => b + c * x + d * x ^ 2 + e * x ^ 3) t := by fun_prop
  have hq : NearMultiple (fun x : ℝ => b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) (fun x => |x| * |b + c * x + d * x ^ 2 + e * x ^ 3|) t :=
    (((NearMultiple.abs C0 N0).mul (NearMultiple.abs C1 N1)).const_mul (1)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|x| * |b + c * x + d * x ^ 2 + e * x ^ 3|) ^ p = |x| ^ p * |b + c * x + d * x ^ 2 + e * x ^ 3| ^ p := Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have p1 := abs_pos.2 n1
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

end OSR.Rubi.S1_3_2
