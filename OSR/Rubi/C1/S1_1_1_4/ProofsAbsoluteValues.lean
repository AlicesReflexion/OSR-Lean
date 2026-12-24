module

public import OSR.Rubi.C1.S1_1_1_4.StatedAbsoluteValues
public import OSR.Toolkit.NestedAbsolutePowers

@[expose] public section

/-!
# Rubi section 1.1.1.4: a locally constant factor of a nested power, with absolute values
-/

namespace OSR.Rubi.S1_1_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule46_corrected_v2fractional_real : CRule.HoldsFX rule46_corrected.heads rule46_corrected .real := by
  refine ⟨by simp [Supported, rule46_corrected.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).reduction_value (by decide) fun env hc t hT => ?_
  simp only [rule46_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have D0 : 0 < a + b * t ∨ a + b * t ≠ 0 ∧ ∃ k : ℤ, m = k := by assumption
  have D1 : 0 < c + d * t ∨ c + d * t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have D2 : 0 < e + f * t ∨ e + f * t ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have D3 : 0 < g + h * t ∨ g + h * t ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D4 : 0 < i * (a + b * t) ^ m * (c + d * t) ^ n * (e + f * t) ^ p * (g + h * t) ^ q ∨ i * (a + b * t) ^ m * (c + d * t) ^ n * (e + f * t) ^ p * (g + h * t) ^ q ≠ 0 ∧ ∃ k : ℤ, r = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x) t := (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have N0 : a + b * t ≠ 0 := ne_zero_of_defined D0
  have C1 : ContinuousAt (fun x : ℝ => c + d * x) t := (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have N1 : c + d * t ≠ 0 := ne_zero_of_defined D1
  have C2 : ContinuousAt (fun x : ℝ => e + f * x) t := (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have N2 : e + f * t ≠ 0 := ne_zero_of_defined D2
  have C3 : ContinuousAt (fun x : ℝ => g + h * x) t := (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have N3 : g + h * t ≠ 0 := ne_zero_of_defined D3
  obtain ⟨κ, hκ⟩ : NearMultiple (fun x : ℝ => (i * (a + b * x) ^ m * (c + d * x) ^ n * (e + f * x) ^ p * (g + h * x) ^ q) ^ r) (fun x => (|a + b * x| ^ m * |c + d * x| ^ n * |e + f * x| ^ p * |g + h * x| ^ q) ^ r) t :=
    (((((NearMultiple.abs C0 N0).rpow D0).const_mul i).mul ((NearMultiple.abs C1 N1).rpow D1)).mul ((NearMultiple.abs C2 N2).rpow D2) |>.mul ((NearMultiple.abs C3 N3).rpow D3) |>.rpow D4)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1, C2.eventually_ne N2, C3.eventually_ne N3] with x hx n0 n1 n2 n3 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x| ^ m * |c + d * x| ^ n * |e + f * x| ^ p * |g + h * x| ^ q) ^ r = |a + b * x| ^ (m * r) * |c + d * x| ^ (n * r) * |e + f * x| ^ (p * r) * |g + h * x| ^ (q * r) := by
    have a0 := Real.rpow_pos_of_pos (abs_pos.2 n0) m
    have a1 := Real.rpow_pos_of_pos (abs_pos.2 n1) n
    have a2 := Real.rpow_pos_of_pos (abs_pos.2 n2) p
    have a3 := Real.rpow_pos_of_pos (abs_pos.2 n3) q
    rw [Real.mul_rpow (mul_pos (mul_pos a0 a1) a2).le a3.le, Real.mul_rpow (mul_pos a0 a1).le a2.le,
      Real.mul_rpow a0.le a1.le]
    simp only [← Real.rpow_mul (abs_nonneg _)]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have p1 := abs_pos.2 n1
  have p2 := abs_pos.2 n2
  have p3 := abs_pos.2 n3
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-(1)) * hf

end OSR.Rubi.S1_1_1_4
