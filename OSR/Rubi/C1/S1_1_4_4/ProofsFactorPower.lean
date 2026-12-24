module

public import OSR.Rubi.C1.S1_1_4_4.StatedFactorPower
public import OSR.Toolkit.NestedAbsolutePowers

@[expose] public section

/-!
# Rubi section 1.1.4.4: the power of a multiple of x, with absolute values
-/

namespace OSR.Rubi.S1_1_4_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule3_corrected_v2fractional_real : CRule.HoldsFX rule3_corrected.heads rule3_corrected .real := by
  refine ⟨by simp [Supported, rule3_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule3_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < c * t ∨ c * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have h1 := ne_zero_of_defined D
  have fac : ∀ x : ℝ, c * x = c * ((x)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  have N0 := h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have hq : NearMultiple (fun x : ℝ => c * x) (fun x => |x|) t :=
    ((NearMultiple.abs C0 N0).const_mul (c)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

theorem rule4_corrected_v2fractional_real : CRule.HoldsFX rule4_corrected.heads rule4_corrected .real := by
  refine ⟨by simp [Supported, rule4_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule4_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < c * t ∨ c * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have h1 := ne_zero_of_defined D
  have fac : ∀ x : ℝ, c * x = c * ((x)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  have N0 := h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have hq : NearMultiple (fun x : ℝ => c * x) (fun x => |x|) t :=
    ((NearMultiple.abs C0 N0).const_mul (c)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

theorem rule8_corrected_v2fractional_real : CRule.HoldsFX rule8_corrected.heads rule8_corrected .real := by
  refine ⟨by simp [Supported, rule8_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule8_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < c * t ∨ c * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have h1 := ne_zero_of_defined D
  have fac : ∀ x : ℝ, c * x = c * ((x)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  have N0 := h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have hq : NearMultiple (fun x : ℝ => c * x) (fun x => |x|) t :=
    ((NearMultiple.abs C0 N0).const_mul (c)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

theorem rule9_corrected_v2fractional_real : CRule.HoldsFX rule9_corrected.heads rule9_corrected .real := by
  refine ⟨by simp [Supported, rule9_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule9_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < c * t ∨ c * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have h1 := ne_zero_of_defined D
  have fac : ∀ x : ℝ, c * x = c * ((x)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  have N0 := h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have hq : NearMultiple (fun x : ℝ => c * x) (fun x => |x|) t :=
    ((NearMultiple.abs C0 N0).const_mul (c)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

end OSR.Rubi.S1_1_4_4
