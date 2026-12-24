module

public import OSR.Rubi.C1.S1_2_2_2.Proofs2
public import OSR.Toolkit.OpenSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs for every exponent -/

namespace OSR.Rubi.S1_2_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule25_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.reduction (derivative% rule25) rfl (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d * x) (e := m + 2) (r := P.pow (d * x) m * (d * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * d ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * d ^ 2 * (m + 1) = a * (m + 1) * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d * x) m = X2 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule25_fractional_real : rule25.HoldsF .real := rule25_reduction Laws.real .real

theorem rule25_fractional_complex : rule25.HoldsF .complex := rule25_reduction Laws.complex .complex

theorem rule14_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule14.x rule14.conditions rule14.body rule14.result rule14.integrals
        rule14.substs := by
  refine antiderivSubstHoldsF_open (x := "x") (N := "I1") (by decide) fun env _ =>
    ⟨2⁻¹, fun v => v ^ 2, fun v hF => ?_⟩
  simp only [rule14, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e : env "a" + env "b" * v ^ 2 + env "c" * v ^ 4 =
      env "a" + env "b" * v ^ 2 + env "c" * (v ^ 2) ^ 2 := by ring
  rw [e] at hF ⊢
  refine ⟨?_, 2 * v, by simpa using hasDerivAt_pow 2 v, by ring⟩
  have hc : ContinuousAt (fun u => env "a" + env "b" * u + env "c" * u ^ 2) (v ^ 2) := by fun_prop
  exact hc.eventually (L.pow.defined_nhds _ _ hF)

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_subst Laws.real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_subst Laws.complex

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d * x) (e := m + 2) (r := P.pow (d * x) m * (d * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  refine ⟨⟨hp3.1, H7⟩, ⟨⟨hp1.1, hn2⟩, mul_ne_zero (H3) (pow_ne_zero _ (H2))⟩, ?_⟩
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_reduction Laws.real .real

theorem rule26_fractional_complex : rule26.HoldsF .complex := rule26_reduction Laws.complex .complex

theorem listRule1_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P listRule1.x listRule1.conditions listRule1.body listRule1.result
        listRule1.integrals listRule1.substs := by
  refine antiderivSubstHoldsF_open (x := "x") (N := "I1") (by decide) fun env _ =>
    ⟨2⁻¹, fun v => v ^ 2, fun v hF => ?_⟩
  simp only [listRule1, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e : env "a" + env "b" * v ^ 2 + env "c" * v ^ 4 =
      env "a" + env "b" * v ^ 2 + env "c" * (v ^ 2) ^ 2 := by ring
  rw [e] at hF ⊢
  refine ⟨?_, 2 * v, by simpa using hasDerivAt_pow 2 v, by ring⟩
  have hc : ContinuousAt (fun u => env "a" + env "b" * u + env "c" * u ^ 2) (v ^ 2) := by fun_prop
  exact hc.eventually (L.pow.defined_nhds _ _ hF)

theorem listRule1_fractional_real : listRule1.HoldsF .real := listRule1_subst Laws.real

theorem listRule1_fractional_complex : listRule1.HoldsF .complex := listRule1_subst Laws.complex

end OSR.Rubi.S1_2_2_2
