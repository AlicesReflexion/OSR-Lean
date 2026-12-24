module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C1.S1_1_3_2.Stated
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.3.2 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule24` with a change: the point x = 0 is left out (`excluded`: x). Without it: the integrand
has a finite value at x = 0, but the result or a new integrand divides by 0 there. -/
def rule24_nondegenerate : CRule := {rule24 with
  id := rule24.id ++ "_nondegenerate"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  excluded := [(.var "x")]}

/-- The heads `rule24_nondegenerate` uses, with their registered meanings. -/
def rule24_nondegenerate.heads : List OSR.HeadSem := []

theorem rule24_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.var "x") (.int (-1)))) rule24_nondegenerate.body)
      rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  refine L.reduction (derivative% rule24_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule24_nondegenerate, rule24, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  replace H4 := H4.resolve_left (Laws.not_int 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 4) (5 * 4⁻¹) * (a + b * x ^ 4)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 4) (5 * 4⁻¹) * ((a + b * x ^ 4) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨Or.inr hp1.1, mul_ne_zero (pow_ne_zero _ (H3)) (mul_ne_zero (H5) (inv_ne_zero ((L.pow.ne_zero _ _ H4))))⟩, ⟨⟨Or.inr hp1.1, mul_ne_zero (mul_ne_zero (H2) (H3)) (mul_ne_zero (H5) (inv_ne_zero ((L.pow.ne_zero _ _ H4))))⟩, H2⟩, ?_⟩
  have hx1 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *
  generalize eD1 : a + b * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule24_nondegenerate_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule24_nondegenerate.conditions rule24_nondegenerate.body [(.var "x")] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  refine (eventually_ne_zero_linear 0 one_ne_zero t).mono fun v hv => ?_
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule24_nondegenerate_v2fractional_real : CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .real :=
  ⟨by simp [Supported, rule24_nondegenerate.heads], fun E _ => ⟨rule24_nondegenerate_isolated (Laws.realWith E),
    ((rule24_nondegenerate_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule24_nondegenerate_v2fractional_complex : CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .complex :=
  ⟨by simp [Supported, rule24_nondegenerate.heads], fun E _ => ⟨rule24_nondegenerate_isolated (Laws.complexWith E),
    ((rule24_nondegenerate_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule54` with a change: the point x = 0 is left out (`excluded`: x). Without it: the integrand
has a finite value at x = 0, but the result or a new integrand divides by 0 there. -/
def rule54_nondegenerate : CRule := {rule54 with
  id := rule54.id ++ "_nondegenerate"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  excluded := [(.var "x")]}

/-- The heads `rule54_nondegenerate` uses, with their registered meanings. -/
def rule54_nondegenerate.heads : List OSR.HeadSem := []

theorem rule54_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule54_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.var "x") (.int (-1)))) rule54_nondegenerate.body)
      rule54_nondegenerate.result rule54_nondegenerate.integrals := by
  refine L.reduction (derivative% rule54_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule54_nondegenerate, rule54, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  replace H4 := H4.resolve_left (Laws.not_int 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 4) (e := 3 * 4⁻¹) (r := (P.pow (a + b * x ^ 4) (1 * 4⁻¹))⁻¹ * (a + b * x ^ 4)) (-1) 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 4) (e := 3 * 4⁻¹ + -1) (r := (P.pow (a + b * x ^ 4) (1 * 4⁻¹))⁻¹) (-1) 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨Or.inr H4, mul_ne_zero (pow_ne_zero _ (H3)) (H5)⟩, ⟨⟨Or.inr hp1.1, mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)⟩, mul_ne_zero (by norm_num) (H2)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 4) (1 * 4⁻¹) = X1 at *
  field_simp
  ring

theorem rule54_nondegenerate_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule54_nondegenerate.conditions rule54_nondegenerate.body [(.var "x")] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  refine (eventually_ne_zero_linear 0 one_ne_zero t).mono fun v hv => ?_
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule54_nondegenerate_v2fractional_real : CRule.HoldsFX rule54_nondegenerate.heads rule54_nondegenerate .real :=
  ⟨by simp [Supported, rule54_nondegenerate.heads], fun E _ => ⟨rule54_nondegenerate_isolated (Laws.realWith E),
    ((rule54_nondegenerate_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule54_nondegenerate_v2fractional_complex : CRule.HoldsFX rule54_nondegenerate.heads rule54_nondegenerate .complex :=
  ⟨by simp [Supported, rule54_nondegenerate.heads], fun E _ => ⟨rule54_nondegenerate_isolated (Laws.complexWith E),
    ((rule54_nondegenerate_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

end OSR.Rubi.S1_1_3_2
