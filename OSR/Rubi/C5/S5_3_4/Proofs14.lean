module

public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 5.3.4 #144. -/
theorem rule160_listRule144_reduction (L : Laws I P) (lc : LogCalc I) (ac : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule160_listRule144.conditions rule160_listRule144.body
        rule160_listRule144.result rule160_listRule144.integrals := by
  refine L.reduction (derivative% rule160_listRule144) rfl (by decide) fun env hc x hF => ?_
  simp only [rule160_listRule144, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨rfl, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H7) (by linear_combination h)
  have hn2 : 1 + c ^ 2 * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨H6, H7⟩, H7, hn2⟩, ⟨⟨⟨⟨⟨H6, H7⟩, mul_ne_zero (by norm_num) (H3)⟩, H7⟩, H5⟩,
      ⟨fun _ => FnDeriv.ln lc H6 rfl, fun _ => FnDeriv.arctan ac H7 rfl⟩,
      fun _ => FnDeriv.arctan ac H7 rfl⟩, ?_⟩
  have hx1 : f + c ^ 2 * f * x ^ 2 ≠ 0 := (lc.ln_ne _ H6)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H7)
  rw [show 1 + c ^ 2 * x ^ 2 = 1 + (c * x) ^ 2 by ring]
  generalize I.ln (f + c ^ 2 * f * x ^ 2) = X1 at *
  generalize I.arctan (c * x) = X2 at *
  generalize eD1 : f + c ^ 2 * f * x ^ 2 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule160_listRule144_v2fractional_real : CRule.HoldsFX
    rule160_listRule144.heads rule160_listRule144 .real :=
  ⟨by simp [Supported, rule160_listRule144.heads], fun E _ => rule160_listRule144_reduction
      (Laws.realWith E) (LogCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule160_listRule144_v2fractional_complex : CRule.HoldsFX
    rule160_listRule144.heads rule160_listRule144 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule160_listRule144.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule160_listRule144_reduction (Laws.offLog E) (LogCalc.offLog E)
        (ArctanCalc.offLog E)

end OSR.Rubi.S5_3_4
