module

public import OSR.Rubi.C3.S3_5.Proofs1
public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_reduction (Laws.realWith E)
      (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule3.heads])
    (fun _ _ => cutThin_ln_pow (by decide) (by decide))
    fun E _ => rule3_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- Integration by parts of (e x)^m (a + b log(c log(d x^n)^p)). -/
theorem rule5_powerLogLog_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule5_powerLogLog.conditions rule5_powerLogLog.body
        rule5_powerLogLog.result rule5_powerLogLog.integrals := by
  refine L.reduction (derivative% rule5_powerLogLog) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5_powerLogLog, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.shift (v := I.ln (d * P.pow x n)) (e := p + -1) (r := P.pow (I.ln
      (d * P.pow x n)) p * (I.ln (d * P.pow x n))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨H9, ⟨H10, H11⟩, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp1.1, ⟨⟨H10, H11⟩, H12⟩, H13⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.ln lc H11 rfl, fun _ => FnDeriv.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (I.ln (d * P.pow x n)) p ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H10)
  have hx3 : I.ln (d * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (d * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule5_powerLogLog_v2fractional_real : CRule.HoldsFX
    rule5_powerLogLog.heads rule5_powerLogLog .real :=
  ⟨by simp [Supported, rule5_powerLogLog.heads], fun E _ => rule5_powerLogLog_reduction
      (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule5_powerLogLog_v2fractional_complex : CRule.HoldsFX
    rule5_powerLogLog.heads rule5_powerLogLog .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule5_powerLogLog.heads])
    (fun _ _ => cutThin_ln_pow (by decide) (by decide))
    fun E _ => rule5_powerLogLog_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- Integration by parts of log(c log(d x^n)^p). -/
theorem rule3_logPowerLog_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule3_logPowerLog.conditions rule3_logPowerLog.body
        rule3_logPowerLog.result rule3_logPowerLog.integrals := by
  refine L.reduction (derivative% rule3_logPowerLog) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3_logPowerLog, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp2 := L.shift (v := I.ln (d * P.pow x n)) (e := p + -1) (r := P.pow (I.ln
      (d * P.pow x n)) p * (I.ln (d * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp2.2, and_true]
  refine ⟨⟨⟨H5, H6⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨H5, H6⟩, H7⟩, H8⟩, fun _ => FnDeriv.ln lc H6 rfl,
      fun _ => FnDeriv.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (I.ln (d * P.pow x n)) p ≠ 0 := (L.pow_ne H7)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx3 : I.ln (d * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize I.ln (d * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  field_simp
  ring

theorem rule3_logPowerLog_v2fractional_real : CRule.HoldsFX
    rule3_logPowerLog.heads rule3_logPowerLog .real :=
  ⟨by simp [Supported, rule3_logPowerLog.heads], fun E _ => rule3_logPowerLog_reduction
      (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule3_logPowerLog_v2fractional_complex : CRule.HoldsFX
    rule3_logPowerLog.heads rule3_logPowerLog .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule3_logPowerLog.heads])
    (fun _ _ => cutThin_ln_pow (by decide) (by decide))
    fun E _ => rule3_logPowerLog_reduction (Laws.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_5
