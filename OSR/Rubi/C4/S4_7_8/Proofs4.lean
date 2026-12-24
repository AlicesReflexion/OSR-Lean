module

public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs for every exponent -/

namespace OSR.Rubi.S4_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction (derivative% rule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜)) (r :=
      I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 1) = I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹ := zpow_shift (n :=
      k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hp4 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 2) = I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹ := zpow_shift
      (n := k1) (L.pow.ne_zero _ _ H4) 1 (-2) (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d *
      (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp6 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 2)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H2, H3⟩, hp2.1⟩, H1⟩, ⟨⟨H2, H3⟩, ⟨H2, H3⟩, hp3.1⟩, H1⟩, H1⟩,
      fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl⟩,
      ?_⟩
  refine eq_of_relation ((-(I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * b ^ 2 * d ^ 2 * n ^ 2
      * (k1 : 𝕜) * ((k1 : 𝕜) - 1))) / (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2 *
      (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln
      (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.sin (d * (a + b * X2)) = X3 at *
  generalize X3 ^ k1 = X4 at *
  generalize I.cos (d * (a + b * X2)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real .real

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜)) (r :=
      I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 1) = I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹ := zpow_shift (n :=
      k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hp4 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 2) = I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹ := zpow_shift
      (n := k1) (L.pow.ne_zero _ _ H4) 1 (-2) (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d *
      (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp6 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 2)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H2, H3⟩, hp2.1⟩, H1⟩, ⟨⟨⟨H2, H3⟩, hp3.1⟩, H2, H3⟩, H1⟩, H1⟩,
      fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl⟩,
      ?_⟩
  refine eq_of_relation ((-(I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * b ^ 2 * d ^ 2 * n ^ 2
      * (k1 : 𝕜) * ((k1 : 𝕜) - 1))) / (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2 *
      (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln
      (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.cos (d * (a + b * X2)) = X3 at *
  generalize X3 ^ k1 = X4 at *
  generalize I.sin (d * (a + b * X2)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real .real

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, OSR.Rubi.S4_7_8.Helpers.sin, OSR.Rubi.S4_7_8.Helpers.trigArg,
      OSR.Toolkit.Statements.Helpers.integration_add,
      OSR.Toolkit.Statements.Helpers.integration_mul, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Toolkit.Statements.Helpers.integration_inv, OSR.Rubi.S4_7_8.Helpers.trigDen,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Rubi.S4_7_8.Helpers.cos,
      OSR.Toolkit.Statements.Helpers.logLinear, OSR.Toolkit.Statements.Helpers.integration_sq,
      OSR.Toolkit.Statements.Helpers.logCxn, OSR.Toolkit.Statements.Helpers.integration_ln, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨H2, H3⟩, H1⟩, ⟨H2, H3⟩, H1⟩, fun _ => FnDeriv.ln lc H3 rfl,
      fun _ => FnDeriv.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.sin (d * (a + b * X2)) = X3 at *
  generalize I.cos (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := (rule1_reduction Laws.real .real).noIntegrals

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, OSR.Rubi.S4_7_8.Helpers.cos, OSR.Rubi.S4_7_8.Helpers.trigArg,
      OSR.Toolkit.Statements.Helpers.integration_add,
      OSR.Toolkit.Statements.Helpers.integration_mul, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Toolkit.Statements.Helpers.integration_inv, OSR.Rubi.S4_7_8.Helpers.trigDen,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Rubi.S4_7_8.Helpers.sin,
      OSR.Toolkit.Statements.Helpers.logLinear, OSR.Toolkit.Statements.Helpers.integration_sq,
      OSR.Toolkit.Statements.Helpers.logCxn, OSR.Toolkit.Statements.Helpers.integration_ln, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨H2, H3⟩, H1⟩, ⟨H2, H3⟩, H1⟩, fun _ => FnDeriv.ln lc H3 rfl,
      fun _ => FnDeriv.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.cos (d * (a + b * X2)) = X3 at *
  generalize I.sin (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := (rule2_reduction Laws.real .real).noIntegrals

theorem rule13_powerSinLog_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule13_powerSinLog.conditions rule13_powerSinLog.body
        rule13_powerSinLog.result rule13_powerSinLog.integrals := by
  refine L.reduction (derivative% rule13_powerSinLog) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13_powerSinLog, OSR.Toolkit.Statements.Helpers.integration_mul,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Rubi.S4_7_8.Helpers.sin, OSR.Rubi.S4_7_8.Helpers.trigArg,
      OSR.Toolkit.Statements.Helpers.integration_add, OSR.Toolkit.Statements.Helpers.succ,
      OSR.Rubi.S4_7_8.Helpers.ex1, OSR.Toolkit.Statements.Helpers.integration_inv,
      OSR.Rubi.S4_7_8.Helpers.powTrigDen, OSR.Rubi.S4_7_8.Helpers.cos,
      OSR.Rubi.S4_7_8.Helpers.powTrigCond, OSR.Toolkit.Statements.Helpers.logLinear,
      OSR.Toolkit.Statements.Helpers.integration_sq, OSR.Toolkit.Statements.Helpers.logCxn,
      OSR.Toolkit.Statements.Helpers.integration_ln, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = e *
        (b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨⟨⟨hp1.1, H9, H10⟩, hn2⟩, ⟨hp1.1, H9, H10⟩, hn2⟩, fun _ => FnDeriv.ln lc H10 rfl,
      fun _ => FnDeriv.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize I.sin (d * (a + b * X3)) = X4 at *
  generalize I.cos (d * (a + b * X3)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule13_powerSinLog_fractional_real : rule13_powerSinLog.HoldsF .real :=
    (rule13_powerSinLog_reduction Laws.real .real).noIntegrals

theorem rule14_powerCosLog_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule14_powerCosLog.conditions rule14_powerCosLog.body
        rule14_powerCosLog.result rule14_powerCosLog.integrals := by
  refine L.reduction (derivative% rule14_powerCosLog) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_powerCosLog, OSR.Toolkit.Statements.Helpers.integration_mul,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Rubi.S4_7_8.Helpers.cos, OSR.Rubi.S4_7_8.Helpers.trigArg,
      OSR.Toolkit.Statements.Helpers.integration_add, OSR.Toolkit.Statements.Helpers.succ,
      OSR.Rubi.S4_7_8.Helpers.ex1, OSR.Toolkit.Statements.Helpers.integration_inv,
      OSR.Rubi.S4_7_8.Helpers.powTrigDen, OSR.Rubi.S4_7_8.Helpers.sin,
      OSR.Rubi.S4_7_8.Helpers.powTrigCond, OSR.Toolkit.Statements.Helpers.logLinear,
      OSR.Toolkit.Statements.Helpers.integration_sq, OSR.Toolkit.Statements.Helpers.logCxn,
      OSR.Toolkit.Statements.Helpers.integration_ln, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = e *
        (b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨⟨⟨hp1.1, H9, H10⟩, hn2⟩, ⟨hp1.1, H9, H10⟩, hn2⟩, fun _ => FnDeriv.ln lc H10 rfl,
      fun _ => FnDeriv.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize I.cos (d * (a + b * X3)) = X4 at *
  generalize I.sin (d * (a + b * X3)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule14_powerCosLog_fractional_real : rule14_powerCosLog.HoldsF .real :=
    (rule14_powerCosLog_reduction Laws.real .real).noIntegrals

end OSR.Rubi.S4_7_8
