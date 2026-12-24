module

public import OSR.Rubi.C3.S3_1_4.Proofs1
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs for every exponent -/

namespace OSR.Rubi.S3_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_powerInverseLinearLog_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1_powerInverseLinearLog.conditions
        rule1_powerInverseLinearLog.body rule1_powerInverseLinearLog.result
        rule1_powerInverseLinearLog.integrals := by
  refine L.reduction (derivative% rule1_powerInverseLinearLog) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1_powerInverseLinearLog, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Smooth] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, k1, hi1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H1, H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hn1 : d * x + e ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show d + e * x⁻¹ = (d * x + e) * (1 / x) by field_simp, h, zero_mul])
  have hz1 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H1) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.int_pow (v := d + e * x⁻¹) (e := (k1 : 𝕜)) (r := (d * x + e) ^ k1 * (x ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H3)
      (by ring) (by
      rw [show d + e * x⁻¹ = (d * x + e) * x ^ (-1 : ℤ) by
          field_simp, mul_zpow, ← zpow_mul x, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : e + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp3 := L.int_pow (v := e + d * x) (e := (k1 : 𝕜)) (r := (d * x + e) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show e + d * x = (d * x + e) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp3.1, ⟨H4, H5⟩, H6⟩, ?_⟩
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H1))
  generalize P.pow x n = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (d * x + e) ^ k1 = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize P.pow (a + b * X4) p = X5 at *
  field_simp

theorem rule1_powerInverseLinearLog_fractional_real : rule1_powerInverseLinearLog.HoldsF .real :=
    rule1_powerInverseLinearLog_reduction Laws.real

theorem rule1_powerInverseLinearLog_fractional_complex : rule1_powerInverseLinearLog.HoldsF
    .complex := rule1_powerInverseLinearLog_reduction Laws.complex

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p,
      env "d" = d, env "e" = e, env "r" = r at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (k2 + k3) = x ^ k2 * x ^ k3 := zpow_shift₂ (m := k2) (n := k3)
      (L.pow.ne_zero _ _ H6) 1 1 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := x) (e := (k3 : 𝕜) + (k2 : 𝕜)) (r := x ^ k2 * x ^ k3) (k2 + k3)
      ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2] at H11 ⊢
  have hp4 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp4.2]
  refine ⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp4.1⟩, ⟨hp3.1, ⟨H7, H8⟩, hp4.1⟩, hp2.1, H11⟩, ⟨H4, H4⟩, ?_⟩
  generalize P.pow x n = X1 at *
  generalize x ^ k3 = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize (a + b * I.ln (c * X1)) ^ k1 = X5 at *
  generalize eD1 : d + e * X3 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_reduction Laws.complex

theorem rule23_listRule17_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23_listRule17.conditions rule23_listRule17.body
        rule23_listRule17.result rule23_listRule17.integrals := by
  refine L.reduction (derivative% rule23_listRule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23_listRule17, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + e * x)
      ((k2 : 𝕜) / 2) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp2.2]
  refine ⟨⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, H6, ⟨H7, H8⟩, hp2.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X4 at *
  field_simp
  ring

theorem rule23_listRule17_fractional_complex : rule23_listRule17.HoldsF .complex :=
    rule23_listRule17_reduction Laws.complex

theorem rule23_listRule16Section3_1_5_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23_listRule16Section3_1_5.conditions
        rule23_listRule16Section3_1_5.body rule23_listRule16Section3_1_5.result
        rule23_listRule16Section3_1_5.integrals := by
  refine L.reduction (derivative% rule23_listRule16Section3_1_5) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule23_listRule16Section3_1_5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + e * x)
      ((k2 : 𝕜) / 2) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp2.2]
  refine ⟨⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, H6, ⟨H7, H8⟩, hp2.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X4 at *
  field_simp
  ring

theorem rule23_listRule16Section3_1_5_fractional_complex : rule23_listRule16Section3_1_5.HoldsF
    .complex := rule23_listRule16Section3_1_5_reduction Laws.complex

theorem rule25_listRule18_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25_listRule18.conditions rule25_listRule18.body
        rule25_listRule18.result rule25_listRule18.integrals := by
  refine L.reduction (derivative% rule25_listRule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule25_listRule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "r" = r, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp2 := L.int_pow (v := d + e * P.pow x r) (e := (k2 : 𝕜)) (r := (P.pow x r * e + d) ^ k2) k2
      (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  have hp3 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : (P.pow x r * e + d) ^ (k2 + 1) = (P.pow x r * e + d) ^ k2 * (P.pow x r * e + d) :=
      zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d + e * P.pow x r) (e := (k2 : 𝕜) + 1) (r :=
      (P.pow x r * e + d) ^ k2 * (P.pow x r * e + d)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, hz1])
  simp only [hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨⟨H7, hp4.1⟩, ⟨H9, H10⟩, hp3.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨hp1.1, H7, hp2.1⟩, ⟨H9,
      H10⟩, hp3.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X5 at *
  field_simp
  ring

theorem rule25_listRule18_fractional_complex : rule25_listRule18.HoldsF .complex :=
    rule25_listRule18_reduction Laws.complex

theorem rule25_listRule17Section3_1_5_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25_listRule17Section3_1_5.conditions
        rule25_listRule17Section3_1_5.body rule25_listRule17Section3_1_5.result
        rule25_listRule17Section3_1_5.integrals := by
  refine L.reduction (derivative% rule25_listRule17Section3_1_5) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule25_listRule17Section3_1_5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "r" = r, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp2 := L.int_pow (v := d + e * P.pow x r) (e := (k2 : 𝕜)) (r := (P.pow x r * e + d) ^ k2) k2
      (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  have hp3 := L.int_pow (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : (P.pow x r * e + d) ^ (k2 + 1) = (P.pow x r * e + d) ^ k2 * (P.pow x r * e + d) :=
      zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d + e * P.pow x r) (e := (k2 : 𝕜) + 1) (r :=
      (P.pow x r * e + d) ^ k2 * (P.pow x r * e + d)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, hz1])
  simp only [hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨⟨H7, hp4.1⟩, ⟨H9, H10⟩, hp3.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨hp1.1, H7, hp2.1⟩, ⟨H9,
      H10⟩, hp3.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X5 at *
  field_simp
  ring

theorem rule25_listRule17Section3_1_5_fractional_complex : rule25_listRule17Section3_1_5.HoldsF
    .complex := rule25_listRule17Section3_1_5_reduction Laws.complex

theorem rule10_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result rule10.integrals
        rule10.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hr := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [Dom, val, CondVal] at hr
  refine ⟨fun _ => ((env "n"))⁻¹, fun v => P.pow v (env "n"), fun v hF => ?_⟩
  simp only [rule10, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  obtain ⟨h0, j, hr⟩ := hr
  obtain ⟨⟨k₂, k₃⟩, k₁, -, k₄⟩ := hF
  have hv := L.pow.ne_zero _ _ k₂
  have hN := L.alg.ne_zero _ _ k₂
  have hd : HasStrictDerivAt (fun w => P.pow w (env "n")) ((env "n") * P.pow v
      (env "n") * v⁻¹) v := by
    simpa using hasStrictDerivAt_mul_pow L.pow k₂ 1
  have hrn : (env "r") = (env "n") * j := by rw [← hr]; field_simp
  have e1 : P.pow (P.pow v (env "n")) ((env "r") * ((env "n"))⁻¹) = P.pow v (env "r") := by
    rw [hr, L.pow.pow_int, hrn, (L.alg.mul_int _ _ j k₂).2]
  rw [e1]
  refine ⟨hasDerivAt_const _ _, k₂, fun E hE _ => ⟨by rw [hE "n" (by decide) (by decide)]; exact h0,
    hE "n" (by decide) (by decide)⟩, ⟨k₃, ⟨h0, by rw [hr]; exact L.pow.int_defined _ _ hN⟩, hN,
        k₄⟩, _,
    hd, mul_ne_zero (mul_ne_zero h0 hN) (inv_ne_zero hv), ?_⟩
  field_simp

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_subst Laws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_subst Laws.complex

end OSR.Rubi.S3_1_4
