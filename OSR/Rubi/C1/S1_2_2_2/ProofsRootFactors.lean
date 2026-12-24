module

public import OSR.Rubi.C1.S1_2_2_2.StatedRootFactors
public import OSR.Toolkit.NestedAbsolutePowers

@[expose] public section

/-!
# Rubi section 1.2.2.2: the factors of a quadratic, with absolute values
-/

namespace OSR.Rubi.S1_2_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule43_corrected_v2fractional_real : CRule.HoldsFX rule43_corrected.heads rule43_corrected .real := by
  refine ⟨by simp [Supported, rule43_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule43_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have ha : a ≠ 0 := by assumption
  have hc0 : c ≠ 0 := by assumption
  have hS0 : 0 ≤ b ^ 2 + -1 * 4 * a * c := by
    exact_mod_cast (by assumption : (0 : ℝ) ≤ b ^ (2 : ℝ) + -1 * 4 * a * c)
  have hS : √(b ^ 2 + -1 * 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := by rw [Real.sq_sqrt hS0]; ring
  generalize √(b ^ 2 + -1 * 4 * a * c) = S at *
  obtain ⟨hb1, hb2, -⟩ := quadratic_by_roots (X := 0) hS ha hc0
  have D : 0 < a + b * t ^ 2 + c * t ^ 4 ∨ a + b * t ^ 2 + c * t ^ 4 ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have fac : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 + c * x ^ 4 = a * ((1 + 2 * c * x ^ 2 * (b + S)⁻¹) * (1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹)) := .of_forall fun x => by
    linear_combination (quadratic_by_roots (X := x ^ 2) hS ha hc0).2.2
  have h1 := ne_zero_of_defined D
  rw [fac.self_of_nhds] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨N0, N1⟩ := mul_ne_zero_iff.1 h1
  have C0 : ContinuousAt (fun x : ℝ => 1 + 2 * c * x ^ 2 * (b + S)⁻¹) t := by fun_prop
  have C1 : ContinuousAt (fun x : ℝ => 1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹) t := by fun_prop
  have hq : NearMultiple (fun x : ℝ => a + b * x ^ 2 + c * x ^ 4) (fun x => |1 + 2 * c * x ^ 2 * (b + S)⁻¹| * |1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹|) t :=
    (((NearMultiple.abs C0 N0).mul (NearMultiple.abs C1 N1)).const_mul a).imp fun κ hκ =>
      (hκ.and fac).mono fun x hx => ⟨hx.1.1, hx.2.trans hx.1.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|1 + 2 * c * x ^ 2 * (b + S)⁻¹| * |1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹|) ^ p = |1 + 2 * c * x ^ 2 * (b + S)⁻¹| ^ p * |1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹| ^ p :=
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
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
  · linear_combination (-((d * x) ^ m)) * hf

theorem listRule20_corrected_v2fractional_real : CRule.HoldsFX listRule20_corrected.heads listRule20_corrected .real := by
  refine ⟨by simp [Supported, listRule20_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [listRule20_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have ha : a ≠ 0 := by assumption
  have hc0 : c ≠ 0 := by assumption
  have hS0 : 0 ≤ b ^ 2 + -1 * 4 * a * c := by
    exact_mod_cast (by assumption : (0 : ℝ) ≤ b ^ (2 : ℝ) + -1 * 4 * a * c)
  have hS : √(b ^ 2 + -1 * 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := by rw [Real.sq_sqrt hS0]; ring
  generalize √(b ^ 2 + -1 * 4 * a * c) = S at *
  obtain ⟨hb1, hb2, -⟩ := quadratic_by_roots (X := 0) hS ha hc0
  have D : 0 < a + b * t ^ 2 + c * t ^ 4 ∨ a + b * t ^ 2 + c * t ^ 4 ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have fac : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 + c * x ^ 4 = a * ((1 + 2 * c * x ^ 2 * (b + S)⁻¹) * (1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹)) := .of_forall fun x => by
    linear_combination (quadratic_by_roots (X := x ^ 2) hS ha hc0).2.2
  have h1 := ne_zero_of_defined D
  rw [fac.self_of_nhds] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨N0, N1⟩ := mul_ne_zero_iff.1 h1
  have C0 : ContinuousAt (fun x : ℝ => 1 + 2 * c * x ^ 2 * (b + S)⁻¹) t := by fun_prop
  have C1 : ContinuousAt (fun x : ℝ => 1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹) t := by fun_prop
  have hq : NearMultiple (fun x : ℝ => a + b * x ^ 2 + c * x ^ 4) (fun x => |1 + 2 * c * x ^ 2 * (b + S)⁻¹| * |1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹|) t :=
    (((NearMultiple.abs C0 N0).mul (NearMultiple.abs C1 N1)).const_mul a).imp fun κ hκ =>
      (hκ.and fac).mono fun x hx => ⟨hx.1.1, hx.2.trans hx.1.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|1 + 2 * c * x ^ 2 * (b + S)⁻¹| * |1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹|) ^ p = |1 + 2 * c * x ^ 2 * (b + S)⁻¹| ^ p * |1 + 2 * c * x ^ 2 * (b + -1 * S)⁻¹| ^ p :=
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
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
  · linear_combination (-((d * x) ^ m)) * hf

end OSR.Rubi.S1_2_2_2
