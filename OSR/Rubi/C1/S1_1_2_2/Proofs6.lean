module

public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.2 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule21` with a change: the absolute value |1 + b x²/a| under the root, in the coefficient and
in the integral that remains. The variant holds for every a ≠ 0. Without it: over ℝ the printed
result contains √(1 + b x²/a), which has no value for a < 0 where the integrand has one. The printed
form is right over ℝ exactly for a > 0, and RUBI uses the rule when a is not known to be positive.
-/
def rule21_corrected : CRule := {rule21 with
  id := rule21.id ++ "_corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.pow (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0)]}

theorem rule21_corrected_fractional_real : rule21_corrected.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule21_corrected, rule21,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hv : 0 < a + b * x ^ 2 := arg_pos_of_sqrt_ne (by exact hF.2.2)
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have h4 := hr.2
    have h5 := (Real.sqrt_pos.2 hv).ne'
    have h6 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    refine ⟨by (try simp only [ne_eq, mul_eq_zero, not_or] at hF ⊢); tauto, by tauto, ?_⟩
    field_simp

  · simp only [rule21_corrected, rule21,
      Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
      DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b at *
    simp only [real_root_two, real_rootDefined_two, real_abs, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have hx : 0 < a + b * x ^ 2 := arg_pos_of_sqrt_ne (by exact hF.2.2)
    have hy : 0 < a + b * y ^ 2 := arg_pos_of_sqrt_ne (by exact hG.2.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule21` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of √(1 + b
x²/a), although the integrand is differentiable there. -/
def rule21_offCut : CRule := {rule21 with
  id := rule21.id ++ "_off_cut"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]}

/-- The heads `rule21_offCut` uses, with their registered meanings. -/
def rule21_offCut.heads : List OSR.HeadSem := []

theorem rule21_offCut_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21_offCut.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2))) rule21_offCut.body)
      rule21_offCut.result rule21_offCut.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule21_offCut)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rule21_offCut, rule21, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "a" = a at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5, H6, H7⟩ := hF
  have hn1 := L.of_root_ne H6 H7
  have hn2 : 1 + b * x ^ 2 * a⁻¹ ≠ 0 := by
    rw [show 1 + b * x ^ 2 * a⁻¹ = ((a + b * x ^ 2)) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (hn1) (H1)
  refine ⟨⟨H5, ⟨H1, H4⟩, (L.root_ne H4 hn2)⟩, ⟨⟨⟨H1, H4⟩, H6, H7⟩, fun _ => hn2, fun _ => hn1⟩, fun ψ => ?_⟩
  have hx1 : I.root (1 + b * x ^ 2 * a⁻¹) 2 ≠ 0 := (L.root_ne H4 hn2)
  generalize I.root (1 + b * x ^ 2 * a⁻¹) 2 = X1 at *
  generalize I.root x 2 = X2 at *
  generalize I.root (a + b * x ^ 2) 2 = X3 at *
  generalize eD1 : 1 + b * x ^ 2 * a⁻¹ = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule21_offCut_v2fractional_complex : CRule.HoldsFX rule21_offCut.heads rule21_offCut .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule21_offCut.heads])
    (fun E _ => by
      change CutThin _ _ "x" rule21_offCut.conditions rule21_offCut.body _
      refine cutThin_of_varies fun env hcs t _ e he => ?_
      have ha := ne_of_condF hcs "a" (by simp [rule21_offCut])
      have hb := ne_of_condF hcs "b" (by simp [rule21_offCut])
      obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => ⟨trivial, ⟨trivial, defined_sq _ trivial⟩, defined_inv _ trivial ha⟩,
        (varies_one_add_mul_sq_mul_inv ha hb).congr fun v => by
          simp [evalF, (PowerCalc.complexWith E).pow_two, (PowerCalc.complexWith E).pow_neg_one]⟩)
    fun E _ env hc t hF he => by
      have h1 := AntiderivRecHoldsF.of_added (rule21_offCut_reduction (.offLog E)) hc hF (he.mono fun v hv => by
        exact ⟨⟨trivial, ⟨trivial, defined_sq _ trivial⟩,
          defined_inv _ trivial (ne_of_condF hc "a" (by simp [rule21_offCut]))⟩, trivial,
          (Interp.complex.toInt?_eq _ 2).2 rfl, .inl (hv _ (List.mem_singleton.2 rfl))⟩)
      exact h1

end

end OSR.Rubi.S1_1_2_2
