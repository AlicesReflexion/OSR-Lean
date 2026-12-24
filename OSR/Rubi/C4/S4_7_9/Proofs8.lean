module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.7.9 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S4_7_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The sine is odd. -/
theorem sin_neg_of_laws [CharZero 𝕜] (F : FunCalc I) (w : 𝕜) : I.sin (-w) = -I.sin w := by
  have a := F.sin_add 0 0
  have b := F.cos_add 0 0
  have c := F.sq 0
  rw [add_zero] at a b
  have s0 : I.sin 0 = 0 := by
    by_contra h
    have h1 : 2 * I.cos 0 = 1 := mul_left_cancel₀ h (by linear_combination -a)
    exact one_ne_zero (α := 𝕜) (by linear_combination I.cos 0 * h1 + b - c)
  have c0 : I.cos 0 = 1 := by
    linear_combination b + c - 2 * I.sin 0 * s0
  have a' := F.sin_add w (-w)
  have b' := F.cos_add w (-w)
  rw [add_neg_cancel] at a' b'
  linear_combination (-I.sin (-w)) * F.sq w + I.cos w * (s0 - a') + I.sin w * (b' - c0)

/-- `rule96` with a change: the condition sin((b c - a d)/d) ≠ 0 in place of b c ≠ a d. Without it:
the result contains csc((b c - a d)/d), which has no value where that angle is a multiple of π; b c
≠ a d is not enough. -/
def rule96_nondegenerate : CRule := {rule96 with
  id := rule96.id ++ "_nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), 
    .ne (.var "b") (.int 0), 
    .ne (.app1 .sin (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1))))) (.int 0)]}

theorem rule96_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule96_nondegenerate.conditions rule96_nondegenerate.body rule96_nondegenerate.result
      rule96_nondegenerate.integrals := by
  refine L.reduction (derivative% rule96_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule96_nondegenerate, rule96,
    Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  replace H3 := H3.2
  obtain ⟨H4, H5⟩ := hF
  have h4 := L.fn.sec_ne _ H4
  have h5 := L.fn.sec_ne _ H5
  have s1 := L.fn.sq (a + b * x)
  have s2 := L.fn.sq (c + d * x)
  have hd : (b - d) * (b + d) = 0 := by linear_combination H1
  rcases mul_eq_zero.1 hd with hd | hd
  · obtain rfl : d = b := by linear_combination -hd
    have e : c + d * x = (d * c + -1 * a * d) * d⁻¹ + (a + d * x) := by field_simp; ring
    have k1 := L.fn.sin_add ((d * c + -1 * a * d) * d⁻¹) (a + d * x)
    have k2 := L.fn.cos_add ((d * c + -1 * a * d) * d⁻¹) (a + d * x)
    rw [← e] at k1 k2
    have k : I.sin ((d * c + -1 * a * d) * d⁻¹) = I.sin (c + d * x) * I.cos (a + d * x) -
        I.cos (c + d * x) * I.sin (a + d * x) := by
      rw [k1, k2]
      linear_combination -I.sin ((d * c + -1 * a * d) * d⁻¹) * s1
    have hc := L.fn.csc_of _ H3
    refine ⟨⟨L.fn.tan_of _ h4, L.fn.tan_of _ h5⟩, by tauto, ?_⟩
    simp only [L.fn.sec_eq, L.fn.tan_eq, L.fn.csc_eq]
    rw [k] at H3 ⊢
    field_simp
    ring
  · obtain rfl : d = -b := by linear_combination hd
    have e : (b * c + -1 * a * -b) * b⁻¹ = (a + b * x) + (c + -b * x) := by field_simp; ring
    have e' : (b * c + -1 * a * -b) * (-b)⁻¹ = -((b * c + -1 * a * -b) * b⁻¹) := by
      rw [inv_neg]; ring
    have k := L.fn.sin_add (a + b * x) (c + -b * x)
    rw [← e] at k
    rw [e', sin_neg_of_laws L.fn] at H3
    have h0 := neg_ne_zero.1 H3
    have hb : ¬-b = 0 := neg_ne_zero.2 H2
    have hc := L.fn.csc_of _ h0
    have hc' : I.fnDefined .csc (-((b * c + -1 * a * -b) * b⁻¹)) :=
      L.fn.csc_of _ (by rw [sin_neg_of_laws L.fn]; exact H3)
    rw [e']
    refine ⟨⟨L.fn.tan_of _ h4, L.fn.tan_of _ h5⟩, by tauto, ?_⟩
    simp only [L.fn.sec_eq, L.fn.tan_eq, L.fn.csc_eq, sin_neg_of_laws L.fn]
    rw [k] at h0 ⊢
    generalize I.sin (a + b * x) = S1 at *
    generalize I.cos (a + b * x) = C1 at *
    generalize I.sin (c + -b * x) = S2 at *
    generalize I.cos (c + -b * x) = C2 at *
    field_simp

theorem rule96_nondegenerate_fractional_real : rule96_nondegenerate.HoldsF .real :=
  rule96_nondegenerate_reduction Laws.real

theorem rule96_nondegenerate_fractional_complex : rule96_nondegenerate.HoldsF .complex :=
  rule96_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule97` with a change: the condition sin((b c - a d)/d) ≠ 0 in place of b c ≠ a d. Without it:
the result contains csc((b c - a d)/d), which has no value where that angle is a multiple of π; b c
≠ a d is not enough. -/
def rule97_nondegenerate : CRule := {rule97 with
  id := rule97.id ++ "_nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), 
    .ne (.var "b") (.int 0), 
    .ne (.app1 .sin (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1))))) (.int 0)]}

theorem rule97_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule97_nondegenerate.conditions rule97_nondegenerate.body rule97_nondegenerate.result
      rule97_nondegenerate.integrals := by
  refine L.reduction (derivative% rule97_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule97_nondegenerate, rule97,
    Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  replace H3 := H3.2
  obtain ⟨H4, H5⟩ := hF
  have h4 := L.fn.csc_ne _ H4
  have h5 := L.fn.csc_ne _ H5
  have s1 := L.fn.sq (a + b * x)
  have s2 := L.fn.sq (c + d * x)
  have hd : (b - d) * (b + d) = 0 := by linear_combination H1
  rcases mul_eq_zero.1 hd with hd | hd
  · obtain rfl : d = b := by linear_combination -hd
    have e : c + d * x = (d * c + -1 * a * d) * d⁻¹ + (a + d * x) := by field_simp; ring
    have k1 := L.fn.sin_add ((d * c + -1 * a * d) * d⁻¹) (a + d * x)
    have k2 := L.fn.cos_add ((d * c + -1 * a * d) * d⁻¹) (a + d * x)
    rw [← e] at k1 k2
    have k : I.sin ((d * c + -1 * a * d) * d⁻¹) = I.sin (c + d * x) * I.cos (a + d * x) -
        I.cos (c + d * x) * I.sin (a + d * x) := by
      rw [k1, k2]
      linear_combination -I.sin ((d * c + -1 * a * d) * d⁻¹) * s1
    have hc := L.fn.csc_of _ H3
    refine ⟨⟨L.fn.cot_of _ h4, L.fn.cot_of _ h5⟩, by tauto, ?_⟩
    simp only [L.fn.cot_eq, L.fn.csc_eq]
    rw [k] at H3 ⊢
    field_simp
    ring
  · obtain rfl : d = -b := by linear_combination hd
    have e : (b * c + -1 * a * -b) * b⁻¹ = (a + b * x) + (c + -b * x) := by field_simp; ring
    have e' : (b * c + -1 * a * -b) * (-b)⁻¹ = -((b * c + -1 * a * -b) * b⁻¹) := by
      rw [inv_neg]; ring
    have k := L.fn.sin_add (a + b * x) (c + -b * x)
    rw [← e] at k
    rw [e', sin_neg_of_laws L.fn] at H3
    have h0 := neg_ne_zero.1 H3
    have hb : ¬-b = 0 := neg_ne_zero.2 H2
    have hc := L.fn.csc_of _ h0
    have hc' : I.fnDefined .csc (-((b * c + -1 * a * -b) * b⁻¹)) :=
      L.fn.csc_of _ (by rw [sin_neg_of_laws L.fn]; exact H3)
    rw [e']
    refine ⟨⟨L.fn.cot_of _ h4, L.fn.cot_of _ h5⟩, by tauto, ?_⟩
    simp only [L.fn.cot_eq, L.fn.csc_eq, sin_neg_of_laws L.fn]
    rw [k] at h0 ⊢
    generalize I.sin (a + b * x) = S1 at *
    generalize I.cos (a + b * x) = C1 at *
    generalize I.sin (c + -b * x) = S2 at *
    generalize I.cos (c + -b * x) = C2 at *
    field_simp
    ring

theorem rule97_nondegenerate_fractional_real : rule97_nondegenerate.HoldsF .real :=
  rule97_nondegenerate_reduction Laws.real

theorem rule97_nondegenerate_fractional_complex : rule97_nondegenerate.HoldsF .complex :=
  rule97_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule80` with a change: the zeros of sin(a x) are left out (`excluded`: sin(a x)). Without it:
the integrand has a finite value at the zeros of sin(a x), but the result or a new integrand divides
by 0 there. -/
def rule80_nondegenerate : CRule := {rule80 with
  id := rule80.id ++ "_nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0), .ne (.var "c") (.int 0), .ne (.var "a") (.int 0), .ne (.var "d") (.int 0)]
  excluded := [(.app1 .sin (.app2 .mul (.var "a") (.var "x")))]}

/-- The heads `rule80_nondegenerate` uses, with their registered meanings. -/
def rule80_nondegenerate.heads : List OSR.HeadSem := []

theorem rule80_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule80_nondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.int (-1)))) rule80_nondegenerate.body)
      rule80_nondegenerate.result rule80_nondegenerate.integrals := by
  refine L.reduction (derivative% rule80_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule80_nondegenerate, rule80, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain rfl : d = -(a * c) := by linear_combination hq1
  obtain ⟨H4, H5⟩ := hF
  have hn1 : a * I.cos (a * x) * x - I.sin (a * x) ≠ 0 := fun h => H5 (by linear_combination (c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x))) * h)
  have hn2 : a * (-(a * c)) * I.sin (a * x) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x)) ≠ 0 := by
    rw [show a * (-(a * c)) * I.sin (a * x) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x)) = I.sin (a * x) * a ^ 2 * c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (pow_ne_zero _ H2)) (pow_ne_zero _ H1)) (hn1)
  refine ⟨pow_ne_zero _ (H4), ⟨hn2, pow_ne_zero _ (H3)⟩, ?_⟩
  have hn3 : c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) ≠ 0 := by
    rw [show c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) = (-1) * c * (a * I.cos (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)
  generalize I.sin (a * x) = X1 at *
  generalize I.cos (a * x) = X2 at *
  generalize eD1 : c * X1 + (-(a * c)) * x * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule80_nondegenerate_isolated [CharZero 𝕜] (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule80_nondegenerate.conditions rule80_nondegenerate.body [(.app1 .sin (.app2 .mul (.var "a") (.var "x")))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have h0 : env "a" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "a") (.int 0)) (by simp [rule80_nondegenerate, rule80])
  refine (L.fn.sin_isolated 0 h0 t).mono fun v hv => ?_
  exact ⟨(L.read _ _).2.2 (by simp [Dom]), by
    rw [(L.read _ _).1]
    simpa [val] using hv⟩

theorem rule80_nondegenerate_v2fractional_real : CRule.HoldsFX rule80_nondegenerate.heads rule80_nondegenerate .real :=
  ⟨by simp [Supported, rule80_nondegenerate.heads], fun E _ => ⟨rule80_nondegenerate_isolated (Laws.realWith E),
    ((rule80_nondegenerate_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule80_nondegenerate_v2fractional_complex : CRule.HoldsFX rule80_nondegenerate.heads rule80_nondegenerate .complex :=
  ⟨by simp [Supported, rule80_nondegenerate.heads], fun E _ => ⟨rule80_nondegenerate_isolated (Laws.complexWith E),
    ((rule80_nondegenerate_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

end OSR.Rubi.S4_7_9
