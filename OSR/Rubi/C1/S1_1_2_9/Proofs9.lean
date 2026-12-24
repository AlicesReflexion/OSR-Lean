module

public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.9 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_2_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule101` with a change: the absolute values |1 + b x²/a|, |1 - √(-b/a) x|, and |1 + √(-b/a) x|
under the roots, in the coefficient and in the integral that remains. The variant holds for both
signs of a, with the condition -b/a > 0. Without it: over ℝ the printed result contains √(1 + b
x²/a), which has no value for a < 0 where the integrand has one. The printed form is right over ℝ
exactly for a > 0, and RUBI uses the rule when a is not known to be positive. -/
def rule101_corrected : CRule := {rule101 with
  id := rule101.id ++ "_corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))) (.int 2))) (.int (-1)))))]
  conditions := [.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 0)]}

theorem rule101_corrected_fractional_real : rule101_corrected.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule101_corrected, rule101,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hq := Real.mul_self_sqrt hc.2.le
    have ha : a ≠ 0 := hc.1
    have hF0 := hF.2
    obtain ⟨⟨h1, h2⟩, h3⟩ := mul_ne_zero_iff.1 hF0 |>.imp mul_ne_zero_iff.1 id
    have hv := arg_pos_of_sqrt_ne h3
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have hp : √|1 + -1 * √(-1 * b * a⁻¹) * x| * √|1 + √(-1 * b * a⁻¹) * x| = √|1 + b * x ^ 2 * a⁻¹| := by
      rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul]
      congr 2
      linear_combination -x ^ 2 * hq
    have h4 := hr.2
    rw [← hp] at h4
    have h5 := left_ne_zero_of_mul h4
    have h6 := right_ne_zero_of_mul h4
    have n1 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    have n2 := abs_nonneg (1 + -1 * √(-1 * b * a⁻¹) * x)
    have n3 := abs_nonneg (1 + √(-1 * b * a⁻¹) * x)
    have n4 := hc.2.le
    have n5 := hF.1
    have h7 := hr.2
    have h8 := (Real.sqrt_pos.2 hv).ne'
    refine ⟨⟨by tauto, mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h1) h5) h6⟩, by tauto, ?_⟩
    rw [← hp]
    generalize √(-1 * b * a⁻¹) = q at *
    generalize √|1 + -1 * q * x| = A at *
    generalize √|1 + q * x| = B at *
    field_simp

  · simp only [rule101_corrected, rule101,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have ha : a ≠ 0 := hc.1
    have hx := arg_pos_of_sqrt_ne (right_ne_zero_of_mul hF.2)
    have hy := arg_pos_of_sqrt_ne (right_ne_zero_of_mul hG.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

end OSR.Rubi.S1_1_2_9
