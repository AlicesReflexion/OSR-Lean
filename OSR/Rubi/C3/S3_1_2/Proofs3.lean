module

public import OSR.Rubi.C3.S3_1_2.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Antiderivative of (a + b log(c x^n))/x. -/
theorem rule1_logLinearOverX_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule1_logLinearOverX.conditions rule1_logLinearOverX.body
        rule1_logLinearOverX.result rule1_logLinearOverX.integrals := by
  refine L.reduction (derivative% rule1_logLinearOverX) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1_logLinearOverX, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H4, H5⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H3)⟩,
      fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H4)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  field_simp

theorem rule1_logLinearOverX_v2fractional_real : CRule.HoldsFX
    rule1_logLinearOverX.heads rule1_logLinearOverX .real :=
  ⟨by simp [Supported, rule1_logLinearOverX.heads], fun E _ =>
      (rule1_logLinearOverX_reduction (Laws.realWith E) (LogCalc.realWith E)).noIntegrals⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule1_logLinearOverX_v2fractional_complex : CRule.HoldsFX
    rule1_logLinearOverX.heads rule1_logLinearOverX .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1_logLinearOverX.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      (rule1_logLinearOverX_reduction (Laws.offLog E) (LogCalc.offLog E)).noIntegrals

/-- Antiderivative of (d x)^m (a + b log(c x^n)). -/
theorem rule4_powerLogLinear_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule4_powerLogLinear.conditions rule4_powerLogLinear.body
        rule4_powerLogLinear.result rule4_powerLogLinear.integrals := by
  refine L.reduction (derivative% rule4_powerLogLinear) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4_powerLogLinear, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : d * (m + 1) ≠ 0 := by
    rw [show d * (m + 1) = d * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : d * (m + 1) ^ 2 ≠ 0 := by
    rw [show d * (m + 1) ^ 2 = d * (m + 1) ^ 2 by ring]
    exact mul_ne_zero (H2) (pow_ne_zero _ hn1)
  refine ⟨⟨⟨⟨⟨hp1.1, H8, H9⟩, hn2⟩, hp1.1, hn3⟩, fun _ => FnDeriv.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_powerLogLinear_v2fractional_real : CRule.HoldsFX
    rule4_powerLogLinear.heads rule4_powerLogLinear .real :=
  ⟨by simp [Supported, rule4_powerLogLinear.heads], fun E _ =>
      (rule4_powerLogLinear_reduction (Laws.realWith E) (LogCalc.realWith E)).noIntegrals⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule4_powerLogLinear_v2fractional_complex : CRule.HoldsFX
    rule4_powerLogLinear.heads rule4_powerLogLinear .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule4_powerLogLinear.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      (rule4_powerLogLinear_reduction (Laws.offLog E) (LogCalc.offLog E)).noIntegrals

end OSR.Rubi.S3_1_2
