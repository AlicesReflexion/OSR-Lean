module

public import OSR.Rubi.C3.S3_1_5.Proofs1
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs for every exponent -/

namespace OSR.Rubi.S3_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "d" = d,
      env "e" = e, env "f" = f, env "r" = r, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H3)
      (by ring) (rfl)
  have hp4 := L.int_pow (v := d + e * I.ln (f * P.pow x r)) (e := (k2 : 𝕜)) (r := (d + e * I.ln
      (f * P.pow x r)) ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1 *
      (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H3) 1 (-1)
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r :=
      (a + b * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c * P.pow x n))⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz1)
  have hz2 : (d + e * I.ln (f * P.pow x r)) ^ (k2 - 1) = (d + e * I.ln (f * P.pow x r)) ^ k2 *
      (d + e * I.ln (f * P.pow x r))⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H6) 1 (-1)
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := d + e * I.ln (f * P.pow x r)) (e := (k2 : 𝕜) + -1) (r :=
      (d + e * I.ln (f * P.pow x r)) ^ k2 * (d + e * I.ln (f * P.pow x r))⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp7 := L.int_pow (v := d + e * I.ln (f * P.pow x r)) (e := (k2 : 𝕜) + -1 * 1) (r :=
      (d + e * I.ln (f * P.pow x r)) ^ k2 * (d + e * I.ln (f * P.pow x r))⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp8 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r :=
      (a + b * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c * P.pow x n))⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨⟨⟨H1, H2⟩, hp3.1⟩, ⟨H4, H5⟩, hp7.1⟩, ⟨⟨H1, H2⟩, hp8.1⟩, ⟨H4, H5⟩, hp4.1⟩, ⟨⟨⟨⟨H1, H2⟩,
      hp3.1⟩, ⟨H4, H5⟩, hp4.1⟩, fun _ => FnDeriv.ln lc H2 rfl, fun _ => FnDeriv.ln lc H5 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hx2 : P.pow x r ≠ 0 := (L.pow_ne H4)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H2) (by linear_combination P.pow x n * h)
  have hn2 : f ≠ 0 := fun h => (lc.ln_ne _ H5) (by linear_combination P.pow x r * h)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hx4 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hx5 : d + e * I.ln (f * P.pow x r) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow x n = X1 at *
  generalize P.pow x r = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize I.ln (f * X2) = X4 at *
  generalize (a + b * I.ln (c * X1)) ^ k1 = X5 at *
  generalize (d + e * I.ln (f * X2)) ^ k2 = X6 at *
  generalize eD1 : a + b * I.ln (c * X1) = D1 at *
  generalize eD2 : d + e * I.ln (f * X2) = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real .real

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  simp only [hp1.2]
  have hn1 : d + e * x ≠ 0 := fun h => H9 (by linear_combination x * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, hp1.1⟩, (L.pow.ne_zero _ _ H6)⟩, ⟨⟨H6, H7⟩, hp1.1⟩, hn2⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize (a + b * I.ln (c * X1)) ^ k1 = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_reduction Laws.complex

end OSR.Rubi.S3_1_5
