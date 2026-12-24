module

public import OSR.Rubi.C3.S3_1_1.Proofs
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: proofs for every exponent -/

namespace OSR.Rubi.S3_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, OSR.Rubi.S3_1_1.Helpers.logLin, OSR.Toolkit.Statements.Helpers.integrationRec_v,
      OSR.Toolkit.Statements.Helpers.integrationRec_add,
      OSR.Toolkit.Statements.Helpers.integrationRec_mul,
      OSR.Toolkit.Statements.Helpers.integrationRec_x,
      OSR.Toolkit.Statements.Helpers.integrationRec_ln, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨Hg1, k1, hi1⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c * P.pow x n))⁻¹) 1
      (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c * P.pow x n))⁻¹) 1
      (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨H1, H2⟩, hp3.1⟩, ⟨⟨⟨H1, H2⟩, H3⟩, fun _ => FnDeriv.ln lc H2 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H2) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X3 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_reduction Laws.real .real

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, OSR.Toolkit.Statements.Helpers.logCxn,
      OSR.Toolkit.Statements.Helpers.integration_add,
      OSR.Toolkit.Statements.Helpers.integration_mul, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Toolkit.Statements.Helpers.integration_ln,
      Conds, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Smooth] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H1, H2⟩, fun _ => FnDeriv.ln lc H2 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H2) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  field_simp
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := (rule1_reduction Laws.real .real).noIntegrals

end OSR.Rubi.S3_1_1
