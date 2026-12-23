module

public import OSR.Rubi.C3.S3_3.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- integration.linear_power_log_linear. -/
theorem rule7_linearPowerLogLinear_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule7_linearPowerLogLinear.conditions rule7_linearPowerLogLinear.body
        rule7_linearPowerLogLinear.result rule7_linearPowerLogLinear.integrals := by
  refine L.reduction (derivative% rule7_linearPowerLogLinear) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7_linearPowerLogLinear, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11, H12⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := q + 1) (r := P.pow (f + g * x) q *
      (f + g * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := q + 1 + -1) (r := P.pow (f + g * x) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : g * (q + 1) ≠ 0 := by
    rw [show g * (q + 1) = g * (q + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨hp1.1, (L.pow.ne_zero _ _ H11)⟩, ⟨⟨⟨⟨hp1.1, H11, H12⟩, hn2⟩, hn2⟩,
      fun _ => FnDeriv.ln lc H12 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H11)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) q = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule7_linearPowerLogLinear_v2fractional_real : CRule.HoldsFX
    rule7_linearPowerLogLinear.heads rule7_linearPowerLogLinear .real :=
  ⟨by simp [Supported, rule7_linearPowerLogLinear.heads],
      fun E _ => rule7_linearPowerLogLinear_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule7_linearPowerLogLinear_v2fractional_complex : CRule.HoldsFX
    rule7_linearPowerLogLinear.heads rule7_linearPowerLogLinear .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule7_linearPowerLogLinear.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule7_linearPowerLogLinear_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- integration.power_log_monomial_log_linear. -/
theorem rule38_powerLogMonomialLogLinear_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule38_powerLogMonomialLogLinear.conditions
        rule38_powerLogMonomialLogLinear.body rule38_powerLogMonomialLogLinear.result
        rule38_powerLogMonomialLogLinear.integrals := by
  refine L.reduction (derivative% rule38_powerLogMonomialLogLinear) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rule38_powerLogMonomialLogLinear, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "q" = q, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := g * x) (e := q + 1) (r := P.pow (g * x) q * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * x) (e := q + 1 + -1) (r := P.pow (g * x) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : g * (q + 1) ≠ 0 := by
    rw [show g * (q + 1) = g * (q + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, (L.pow.ne_zero _ _ H14)⟩, ⟨hp1.1, H12, H13⟩, (L.pow.ne_zero _ _ H14)⟩, ⟨⟨⟨⟨⟨hn2,
      ⟨hp1.1, hn3⟩, hp1.1, H12, H13⟩, H14, H15⟩, mul_ne_zero (H2) (pow_ne_zero _ (hn3))⟩, hn2⟩,
      fun _ => FnDeriv.ln lc H13 rfl, fun _ => FnDeriv.ln lc H15 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H14)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H12)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  generalize P.pow (g * x) q = X1 at *
  generalize P.pow x m = X2 at *
  generalize P.pow (d + e * x) n = X3 at *
  generalize I.ln (f * X2) = X4 at *
  generalize I.ln (c * X3) = X5 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule38_powerLogMonomialLogLinear_v2fractional_real : CRule.HoldsFX
    rule38_powerLogMonomialLogLinear.heads rule38_powerLogMonomialLogLinear .real :=
  ⟨by simp [Supported, rule38_powerLogMonomialLogLinear.heads],
      fun E _ => rule38_powerLogMonomialLogLinear_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule38_powerLogMonomialLogLinear_v2fractional_complex : CRule.HoldsFX
    rule38_powerLogMonomialLogLinear.heads rule38_powerLogMonomialLogLinear .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule38_powerLogMonomialLogLinear.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule38_powerLogMonomialLogLinear_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- integration.log_monomial_log_linear_over_x. -/
theorem rule37_logMonomialLogLinearOverX_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule37_logMonomialLogLinearOverX.conditions
        rule37_logMonomialLogLinearOverX.body rule37_logMonomialLogLinearOverX.result
        rule37_logMonomialLogLinearOverX.integrals := by
  refine L.reduction (derivative% rule37_logMonomialLogLinearOverX) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rule37_logMonomialLogLinearOverX, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨⟨H8, H9⟩, H10, H11⟩, mul_ne_zero (by norm_num)
      (H2)⟩, mul_ne_zero (by norm_num) (H2)⟩, fun _ => FnDeriv.ln lc H9 rfl,
      fun _ => FnDeriv.ln lc H11 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (f * X1) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule37_logMonomialLogLinearOverX_v2fractional_real : CRule.HoldsFX
    rule37_logMonomialLogLinearOverX.heads rule37_logMonomialLogLinearOverX .real :=
  ⟨by simp [Supported, rule37_logMonomialLogLinearOverX.heads],
      fun E _ => rule37_logMonomialLogLinearOverX_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule37_logMonomialLogLinearOverX_v2fractional_complex : CRule.HoldsFX
    rule37_logMonomialLogLinearOverX.heads rule37_logMonomialLogLinearOverX .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule37_logMonomialLogLinearOverX.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule37_logMonomialLogLinearOverX_reduction (Laws.offLog E) (LogCalc.offLog E)

/-- integration.power_two_log_linear. -/
theorem rule49_powerTwoLogLinear_reduction (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule49_powerTwoLogLinear.conditions rule49_powerTwoLogLinear.body
        rule49_powerTwoLogLinear.result rule49_powerTwoLogLinear.integrals := by
  refine L.reduction (derivative% rule49_powerTwoLogLinear) rfl (by decide) fun env hc x hF => ?_
  simp only [rule49_powerTwoLogLinear, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
      evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "n" = n, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H10, H13⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨⟨hp1.1, H10, H13⟩, H10, H13⟩, hn2⟩,
      hn2⟩, fun _ => FnDeriv.ln lc H13 rfl, fun _ => FnDeriv.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule49_powerTwoLogLinear_v2fractional_real : CRule.HoldsFX
    rule49_powerTwoLogLinear.heads rule49_powerTwoLogLinear .real :=
  ⟨by simp [Supported, rule49_powerTwoLogLinear.heads],
      fun E _ => rule49_powerTwoLogLinear_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule49_powerTwoLogLinear_v2fractional_complex : CRule.HoldsFX
    rule49_powerTwoLogLinear.heads rule49_powerTwoLogLinear .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule49_powerTwoLogLinear.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule49_powerTwoLogLinear_reduction (Laws.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_3
