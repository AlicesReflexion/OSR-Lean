module

public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S6_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 6.7.8 #47. -/
theorem rule51_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.reduction (derivative% rule51) rfl (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  refine ⟨⟨H5, L.sinh_defined _⟩, ⟨⟨⟨H5, L.cosh_defined _⟩, H1⟩, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination b * h)
  generalize I.ln (b * x) = X1 at *
  generalize I.fn .sinh (a * x * X1) = X2 at *
  field_simp
  ring

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun E _ => rule51_reduction (Laws.realWith E)
      (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule51.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule51_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- RUBI 6.7.8 #48. -/
theorem rule52_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.reduction (derivative% rule52) rfl (by decide) fun env hc x hF => ?_
  simp only [rule52, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  refine ⟨⟨H5, L.cosh_defined _⟩, ⟨⟨⟨H5, L.sinh_defined _⟩, H1⟩, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination b * h)
  generalize I.ln (b * x) = X1 at *
  generalize I.fn .cosh (a * x * X1) = X2 at *
  field_simp
  ring

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ => rule52_reduction (Laws.realWith E)
      (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule52.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule52_reduction (Laws.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S6_7_8
