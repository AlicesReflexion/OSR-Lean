module

public import OSR.Rubi.C1.S1_2_2_1.Proofs1
public import OSR.Rubi.C1.S1_2_2_1.Proofs2
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs for every exponent -/

namespace OSR.Rubi.S1_2_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_weight [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.cond env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [rule3]))
  have hp := (L.cond env _).1 (hc (.int (.var "p")) (by simp [rule3]))
  have h0 := (L.cond env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [rule3]))
  have hn := (L.cond env _).1 (hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by
      simp [rule3]))
  simp only [rule3, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hq hp h0 hn hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p,
      env "u" = u at *
  obtain ⟨k, rfl⟩ := hp
  subst hn
  obtain ⟨⟨h1, h3⟩, h2⟩ := hF
  have hz := (L.alg.mul_int _ _ 2 h1).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hz
  rw [hz] at h2 ⊢
  generalize P.pow x n = y at *
  have e : a + b * y + c * y ^ (2 : ℤ) = c⁻¹ * (b * 2⁻¹ + c * y) ^ 2 := by
    field_simp; norm_cast; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * y ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * y) (2 * k) = ((b * 2⁻¹ + c * y) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * y) (2 * k) :=
    L.pow.defined_of_eq k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨h1, h7⟩, ?_, hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_weight Laws.real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_weight Laws.complex

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction (derivative% rule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, ⟨k1, hi1⟩, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hp1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 2 * (k1 : 𝕜) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 + 1 ≠ 0)
  have hn2 : 4 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_reduction Laws.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_reduction Laws.complex

theorem listRule4_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule4.conditions listRule4.body listRule4.result
        listRule4.integrals := by
  refine L.reduction (derivative% listRule4) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, k1, hi1⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hp1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 2 * (k1 : 𝕜) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 + 1 ≠ 0)
  have hn2 : 4 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule4_fractional_real : listRule4.HoldsF .real := listRule4_reduction Laws.real

theorem listRule4_fractional_complex : listRule4.HoldsF .complex := listRule4_reduction Laws.complex

end OSR.Rubi.S1_2_2_1
