module

public import OSR.Rubi.C3.S3_1_3.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S3_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- integration.log_power_over_linear_square. -/
theorem rule8_logPowerOverLinearSquare_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule8_logPowerOverLinearSquare.conditions
        rule8_logPowerOverLinearSquare.body rule8_logPowerOverLinearSquare.result
        rule8_logPowerOverLinearSquare.integrals := by
  refine L.reduction (derivative% rule8_logPowerOverLinearSquare) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rule8_logPowerOverLinearSquare, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp2 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1) (r := P.pow (a + b * I.ln
      (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1 * 1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  have hn1 : d + e * x ≠ 0 := fun h => H9 (by linear_combination (d + e * x) * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, hn2⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8⟩, mul_ne_zero (H4) (hn2)⟩, H4⟩,
      fun _ => FnDeriv.ln lc H7 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule8_logPowerOverLinearSquare_v2fractional_real : CRule.HoldsFX
    rule8_logPowerOverLinearSquare.heads rule8_logPowerOverLinearSquare .real :=
  ⟨by simp [Supported, rule8_logPowerOverLinearSquare.heads],
      fun E _ => rule8_logPowerOverLinearSquare_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule8_logPowerOverLinearSquare_v2fractional_complex : CRule.HoldsFX
    rule8_logPowerOverLinearSquare.heads rule8_logPowerOverLinearSquare .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule8_logPowerOverLinearSquare.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule8_logPowerOverLinearSquare_reduction (Laws.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_1_3
