module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.7 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule3` with a change: the conditions a ≠ 0 and b ≠ 0. Without it: the result divides by a b, so
it has no value where that is 0, although the integrand has one. -/
def rule3_nondegenerate : CRule := {rule3 with
  id := rule3.id ++ "_nondegenerate"
  conditions := rule3.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]}

theorem rule3_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  refine L.reduction (derivative% rule3_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3_nondegenerate, rule3, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  replace H3 := H3.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H3 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (a + b * x ^ 2) 2 * (a + b * x ^ 2)) 1 H3
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H4 ⊢
  have hn1 : a * b * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show a * b * I.root (a + b * x ^ 2) 2 = a * b * I.root (a + b * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H3)))
  refine ⟨⟨⟨hr1, hn1⟩, fun _ => (L.pow.ne_zero _ _ H3)⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H3))
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real := (rule3_nondegenerate_reduction Laws.real).noIntegrals

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex := (rule3_nondegenerate_reduction Laws.complex).noIntegrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule55` with a change: the point x = c/d is left out (`excluded`: c - d x). Without it: the
integrand has a finite value at the zero of c - d x, but the result or a new integrand divides by 0
there. -/
def rule55_nondegenerate : CRule := {rule55 with
  id := rule55.id ++ "_nondegenerate"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]}

/-- The heads `rule55_nondegenerate` uses, with their registered meanings. -/
def rule55_nondegenerate.heads : List OSR.HeadSem := []

theorem rule55_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule55_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) rule55_nondegenerate.body)
      rule55_nondegenerate.result rule55_nondegenerate.integrals := by
  refine L.reduction (derivative% rule55_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule55_nondegenerate, rule55, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hn1 : -c + d * x ≠ 0 := fun h => H6 (by linear_combination -1 * h)
  have hn2 : c ^ 2 + -1 * d ^ 2 * x ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * x ^ 2 = (-1) * (-c + d * x) * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  refine ⟨⟨⟨H7, hn2⟩, H7, hn2⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : c ^ 2 + -1 * d ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : c + -1 * d * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule55_nondegenerate_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule55_nondegenerate.conditions rule55_nondegenerate.body [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have h0 : env "d" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule55_nondegenerate, rule55])
  refine (eventually_ne_zero_linear (env "c") (b := -1 * env "d")
    (mul_ne_zero (by norm_num) h0) t).mono fun v hv => ?_
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule55_nondegenerate_v2fractional_real : CRule.HoldsFX rule55_nondegenerate.heads rule55_nondegenerate .real :=
  ⟨by simp [Supported, rule55_nondegenerate.heads], fun E _ => ⟨rule55_nondegenerate_isolated (Laws.realWith E),
    ((rule55_nondegenerate_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule55_nondegenerate_v2fractional_complex : CRule.HoldsFX rule55_nondegenerate.heads rule55_nondegenerate .complex :=
  ⟨by simp [Supported, rule55_nondegenerate.heads], fun E _ => ⟨rule55_nondegenerate_isolated (Laws.complexWith E),
    ((rule55_nondegenerate_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule56` with a change: the point x = c/d is left out (`excluded`: c - d x). Without it: the
integrand has a finite value at the zero of c - d x, but the result or a new integrand divides by 0
there. -/
def rule56_nondegenerate : CRule := {rule56 with
  id := rule56.id ++ "_nondegenerate"
  conditions := [.int (.var "n"), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]}

/-- The heads `rule56_nondegenerate` uses, with their registered meanings. -/
def rule56_nondegenerate.heads : List OSR.HeadSem := []

theorem rule56_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule56_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) rule56_nondegenerate.body)
      rule56_nondegenerate.result rule56_nondegenerate.integrals := by
  refine L.reduction (derivative% rule56_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule56_nondegenerate, rule56, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn2 : -c + d * x ≠ 0 := fun h => H6 (by linear_combination -1 * h)
  have hn3 : c ^ 2 + -1 * d ^ 2 * x ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * x ^ 2 = (-1) * (-c + d * x) * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H7))
  have hk : c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ = 1 / (c + d * x) := by
    rw [eq_div_iff hx1]
    linear_combination mul_inv_cancel₀ hn3
  have hn1 : c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ ≠ 0 := by
    rw [hk]
    exact div_ne_zero (one_ne_zero) ((L.pow.ne_zero _ _ H7))
  have hp2 := L.int_pow (v := c * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹ + -1 * d * x * (c ^ 2 + -1 * d ^ 2 * x ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (c + d * x) ^ k1) (-k1) (hn1)
      (by push_cast; ring) (by
      rw [hk, one_div, ← zpow_neg_one, ← zpow_mul (c + d * x), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H8, ⟨hn3, hn3⟩, hp2.1⟩, ?_⟩
  ring

theorem rule56_nondegenerate_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule56_nondegenerate.conditions rule56_nondegenerate.body [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have h0 : env "d" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule56_nondegenerate, rule56])
  refine (eventually_ne_zero_linear (env "c") (b := -1 * env "d")
    (mul_ne_zero (by norm_num) h0) t).mono fun v hv => ?_
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule56_nondegenerate_v2fractional_real : CRule.HoldsFX rule56_nondegenerate.heads rule56_nondegenerate .real :=
  ⟨by simp [Supported, rule56_nondegenerate.heads], fun E _ => ⟨rule56_nondegenerate_isolated (Laws.realWith E),
    ((rule56_nondegenerate_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule56_nondegenerate_v2fractional_complex : CRule.HoldsFX rule56_nondegenerate.heads rule56_nondegenerate .complex :=
  ⟨by simp [Supported, rule56_nondegenerate.heads], fun E _ => ⟨rule56_nondegenerate_isolated (Laws.complexWith E),
    ((rule56_nondegenerate_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule60` with a change: the absolute value |1 + b x²/a| under the root, in the coefficient and
in the integral that remains. The variant holds for every a ≠ 0. Without it: over ℝ the printed
result contains √(1 + b x²/a), which has no value for a < 0 where the integrand has one. The printed
form is right over ℝ exactly for a > 0, and RUBI uses the rule when a is not known to be positive.
-/
def rule60_corrected : CRule := {rule60 with
  id := rule60.id ++ "_corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0)]}

theorem rule60_corrected_fractional_real : rule60_corrected.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule60_corrected, rule60,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hv : 0 < a + b * x ^ 2 := arg_pos_of_sqrt_ne (by exact hF.2.2)
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have h4 := hr.2
    have h5 := (Real.sqrt_pos.2 hv).ne'
    have h6 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    refine ⟨by (try simp only [ne_eq, mul_eq_zero, not_or] at hF ⊢); tauto, by tauto, ?_⟩
    field_simp

  · simp only [rule60_corrected, rule60,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have hx : 0 < a + b * x ^ 2 := arg_pos_of_sqrt_ne (by exact hF.2.2)
    have hy : 0 < a + b * y ^ 2 := arg_pos_of_sqrt_ne (by exact hG.2.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule63` with a change: the absolute value |1 + b x²/a| under the root, in the coefficient and
in the integral that remains. The variant holds for every a ≠ 0. Without it: over ℝ the printed
result contains √(1 + b x²/a), which has no value for a < 0 where the integrand has one. The printed
form is right over ℝ exactly for a > 0, and RUBI uses the rule when a is not known to be positive.
-/
def rule63_corrected : CRule := {rule63 with
  id := rule63.id ++ "_corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0)]}

theorem rule63_corrected_fractional_real : rule63_corrected.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule63_corrected, rule63,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hv : 0 < a + b * x ^ 2 := arg_pos_of_sqrt_ne (by exact right_ne_zero_of_mul hF.2)
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have h4 := hr.2
    have h5 := (Real.sqrt_pos.2 hv).ne'
    have h6 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    refine ⟨by (try simp only [ne_eq, mul_eq_zero, not_or] at hF ⊢); tauto, by tauto, ?_⟩
    field_simp

  · simp only [rule63_corrected, rule63,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have hx : 0 < a + b * x ^ 2 := arg_pos_of_sqrt_ne (by exact right_ne_zero_of_mul hF.2)
    have hy : 0 < a + b * y ^ 2 := arg_pos_of_sqrt_ne (by exact right_ne_zero_of_mul hG.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

end OSR.Rubi.S1_1_2_7
