module

public import OSR.Rubi.C1.S1_1_2_8.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule101_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule101_complexCoefficients.conditions rule101_complexCoefficients.body rule101_complexCoefficients.result rule101_complexCoefficients.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule101_complexCoefficients, Away, Conds, CondVal, Doms, Dom, val, withHoles,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, ⟨H6, Hr⟩, -⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.radicand_linear (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H3
  have hr2 : e * x ≠ 0 := L.radicand_linear (a := 0) (b := e) (f := fun y => e * y)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hq_1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ Hr]; field_simp
  have hn1 : x + I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x - I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn2 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a
        * b⁻¹) 2 + x) = I.root (c + d * x) 2 * I.root (e * x) 2 * (x + I.root (-1 * a
        * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H8 hr1)) ((L.root_ne H7 hr2))) (hn1)
  have hn3 : x - I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x + I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) = (-1)
        * I.root (c + d * x) 2 * I.root (e * x) 2 * (x - I.root (-1 * a * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne H8 hr1))) ((L.root_ne H7 hr2))) (hn3)
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H5, Hr⟩, hn2⟩, ⟨⟨H7, H8⟩, H5,
      Hr⟩, hn4⟩, ⟨mul_ne_zero (by norm_num) (H5),
      mul_ne_zero (by norm_num) (H5)⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * b⁻¹) 2 ≠ 0 := (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H5))))
  have hn5 : x ≠ 0 := fun h => hr2 (by linear_combination e * h)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H8 hr1)
  have hx3 : I.root (e * x) 2 ≠ 0 := (L.root_ne H7 hr2)
  have hn6 : I.root (-1 * a * b⁻¹) 2 + x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : I.root (-1 * a * b⁻¹) 2 + -1 * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn9 : a + b * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hd1 : x ≠ 0 := hn5
  have hs2 := L.root_sq _ H8
  have hs3 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.root (e * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (-1 * a * b⁻¹) 2 = X3 at *
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H1).1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : a = -(b * X3 ^ 2) := by linear_combination hs3
  generalize eD1 : X3 + x = D1 at *
  generalize eD2 : X3 + -1 * x = D2 at *
  generalize eD3 : (-(b * X3 ^ 2)) + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule101_complexCoefficients_fractional_real : rule101_complexCoefficients.HoldsF .real := rule101_complexCoefficients_linear NearLaws.real

theorem rule101_complexCoefficients_fractional_complex : rule101_complexCoefficients.HoldsF .complex := rule101_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_1_2_8
