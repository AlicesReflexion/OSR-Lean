module

public import OSR.Rubi.C1.S1_2_1_2.StatedMonomialRoots
public import OSR.Toolkit.NestedAbsolutePowers

@[expose] public section

/-!
# Rubi section 1.2.1.2: a root of a product with a power of x, with absolute values
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule77_corrected_v2fractional_real : CRule.HoldsFX rule77_corrected.heads rule77_corrected .real := by
  refine ⟨by simp [Supported, rule77_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [rule77_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "b" = b, env "c" = c at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  refine ⟨1, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(b * x + c * x ^ 2) ≠ 0 := by assumption
  have hP := pos_of_sqrt hR
  have fac : b * x + c * x ^ 2 = x * (b + c * x) := by ring
  have hv := hP.ne'
  rw [fac] at hv
  obtain ⟨n0, n1⟩ := mul_ne_zero_iff.1 hv
  have e : √(b * x + c * x ^ 2) = √|x| * √|b + c * x| := by
    rw [← abs_of_pos hP, fac, abs_mul]
    exact Real.sqrt_mul (abs_nonneg _) _
  have hM : √|x| * √|b + c * x| ≠ 0 := e ▸ hR
  have hx : 0 < |x| := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · rw [e, mul_inv_cancel₀ hM]
  · rw [e]; ring

theorem listRule88_corrected_v2fractional_real : CRule.HoldsFX listRule88_corrected.heads listRule88_corrected .real := by
  refine ⟨by simp [Supported, listRule88_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t _ => ?_
  simp only [listRule88_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "b" = b, env "c" = c at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, Toolkit.sqrt_withExt, Toolkit.rootDefined_withExt, true_and, and_true] at hc ⊢
  refine ⟨1, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(b * x + c * x ^ 2) ≠ 0 := by assumption
  have hP := pos_of_sqrt hR
  have fac : b * x + c * x ^ 2 = x * (b + c * x) := by ring
  have hv := hP.ne'
  rw [fac] at hv
  obtain ⟨n0, n1⟩ := mul_ne_zero_iff.1 hv
  have e : √(b * x + c * x ^ 2) = √|x| * √|b + c * x| := by
    rw [← abs_of_pos hP, fac, abs_mul]
    exact Real.sqrt_mul (abs_nonneg _) _
  have hM : √|x| * √|b + c * x| ≠ 0 := e ▸ hR
  have hx : 0 < |x| := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · rw [e, mul_inv_cancel₀ hM]
  · rw [e]; ring

end OSR.Rubi.S1_2_1_2
