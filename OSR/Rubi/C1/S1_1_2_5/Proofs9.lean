module

public import OSR.Rubi.C1.S1_1_2_5.Stated4
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule14_complexCoefficients.conditions rule14_complexCoefficients.body rule14_complexCoefficients.result rule14_complexCoefficients.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule14_complexCoefficients, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H3, H4, H5, H6, H7, H8⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.radicand_pow (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H9 hr1)) (H11)
  refine ⟨⟨⟨H10, H9, (L.root_ne H9 hr1)⟩, H10, H9, hn2⟩, ⟨H8, H8⟩, ?_⟩
  have hr2 : e + f * x ^ 2 ≠ 0 := L.radicand_pow (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H5 H6
  have hx1 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne H10 hr2)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H9 hr1)
  have hs1 := L.root_sq _ H9
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule14_complexCoefficients_fractional_real : rule14_complexCoefficients.HoldsF .real := rule14_complexCoefficients_linear NearLaws.real

theorem rule14_complexCoefficients_fractional_complex : rule14_complexCoefficients.HoldsF .complex := rule14_complexCoefficients_linear NearLaws.complex

theorem rule16_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16_complexCoefficients.conditions rule16_complexCoefficients.body rule16_complexCoefficients.result rule16_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule16_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : I.root (c + d
      * x ^ 2) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2)) * h)
  have hn2 : I.root (e + f
      * x ^ 2) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (c + d * x ^ 2) 2 * (a + b * x ^ 2)) * h)
  have hn3 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * x ^ 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2) * h)
  have hn5 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn4)
  refine ⟨⟨⟨⟨H10, H11⟩, hn3⟩, H11, H10, hn5⟩, ⟨H9, H9⟩, ?_⟩
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hs1 := L.root_sq _ H11
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : e = -(f * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : b * (-(f * x ^ 2) + X2 ^ 2) + -1 * a * f = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule16_complexCoefficients_fractional_real : rule16_complexCoefficients.HoldsF .real := rule16_complexCoefficients_linear Laws.real

theorem rule16_complexCoefficients_fractional_complex : rule16_complexCoefficients.HoldsF .complex := rule16_complexCoefficients_linear Laws.complex

theorem rule24_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24_complexCoefficients.conditions rule24_complexCoefficients.body rule24_complexCoefficients.result rule24_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule24_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.half_pow (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H7))) (H9)
  refine ⟨⟨⟨H8, hr1, hn1⟩, H8, hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨pow_ne_zero _ (H6),
      pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule24_complexCoefficients_fractional_real : rule24_complexCoefficients.HoldsF .real := rule24_complexCoefficients_linear Laws.real

theorem rule24_complexCoefficients_fractional_complex : rule24_complexCoefficients.HoldsF .complex := rule24_complexCoefficients_linear Laws.complex

theorem rule21_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule21_complexCoefficients.conditions rule21_complexCoefficients.body rule21_complexCoefficients.result rule21_complexCoefficients.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule21_complexCoefficients, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.radicand_pow (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hr2 : e + f * x ^ 2 ≠ 0 := L.radicand_pow (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H5 H6
  have hn1 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hr1)) ((L.root_ne H8 hr2))
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (e + f * x ^ 2) 2 * h)
  have hn3 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H7 hr1)) ((L.root_ne H8 hr2))) (hn2)
  refine ⟨⟨⟨⟨H7, H8⟩, hn1⟩, ⟨H7, H8⟩, hn3⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hr1)
  have hx2 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hr2)
  have hn4 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule21_complexCoefficients_fractional_real : rule21_complexCoefficients.HoldsF .real := rule21_complexCoefficients_linear NearLaws.real

theorem rule21_complexCoefficients_fractional_complex : rule21_complexCoefficients.HoldsF .complex := rule21_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_1_2_5
