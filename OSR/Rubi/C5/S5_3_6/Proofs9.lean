module

public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 5.3.6 #13. -/
theorem rule13_reduction (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "c" = c, env "d" = d at *
  obtain ⟨rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  refine ⟨⟨⟨H5, mul_ne_zero (mul_ne_zero (H2) (H3)) (H1)⟩, fun _ => FnDeriv.arctan ac H5 rfl⟩, ?_⟩
  have hx1 : 1 + (a * x) ^ 2 ≠ 0 := (ac.ne _ H5)
  generalize I.arctan (a * x) = X1 at *
  generalize I.exp (n * X1) = X2 at *
  generalize eD1 : 1 + (a * x) ^ 2 = D1 at *
  generalize eD2 : c + a ^ 2 * c * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ =>
      (rule13_reduction (Laws.realWith E) (ArctanCalc.realWith E)).noIntegrals⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule13.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      (rule13_reduction (Laws.offLog E) (ArctanCalc.offLog E)).noIntegrals

/-- RUBI 5.3.6 #55. -/
theorem rule57_reduction (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  refine L.reduction (derivative% rule57) rfl (by decide) fun env hc x hF => ?_
  simp only [rule57, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "c" = c, env "d" = d at *
  obtain ⟨rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  refine ⟨⟨⟨⟨H5, H6⟩, mul_ne_zero (mul_ne_zero (H2) (H3)) (H1)⟩, fun _ => FnDeriv.arctan ac H6 rfl⟩,
      ?_⟩
  have hn1 : x ≠ 0 := fun h => H5 (by linear_combination a * h)
  have hx1 : 1 + (a * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H6)
  generalize I.arctan (a * x)⁻¹ = X1 at *
  generalize I.exp (n * X1) = X2 at *
  generalize eD1 : 1 + (a * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : c + a ^ 2 * c * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun E _ =>
      (rule57_reduction (Laws.realWith E) (ArctanCalc.realWith E)).noIntegrals⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule57.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      (rule57_reduction (Laws.offLog E) (ArctanCalc.offLog E)).noIntegrals

end OSR.Rubi.S5_3_6
