module

public import OSR.Rubi.C1.S1_2_2_4.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule40_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40_complexCoefficients.conditions rule40_complexCoefficients.body rule40_complexCoefficients.result rule40_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hr, -⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H6) (H8)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))))
  refine ⟨⟨⟨H7, Hr, hn3⟩, H7, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)))
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (-1 * a * c) 2 = X2 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X2 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X2 + c * x ^ 2 = D2 at *
  generalize eD3 : X2 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule40_complexCoefficients_fractional_real : rule40_complexCoefficients.HoldsF .real := rule40_complexCoefficients_linear Laws.real

theorem rule40_complexCoefficients_fractional_complex : rule40_complexCoefficients.HoldsF .complex := rule40_complexCoefficients_linear Laws.complex

theorem rule60_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule60_complexCoefficients.conditions rule60_complexCoefficients.body rule60_complexCoefficients.result rule60_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule60_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, Hr, -⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H7) (H10)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7))))
  refine ⟨⟨⟨⟨H8, H9⟩, Hr, hn3⟩, ⟨H8, H9⟩, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7)))
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize I.root (-1 * a * c) 2 = X3 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X3 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X3 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X3 + c * x ^ 2 = D2 at *
  generalize eD3 : X3 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule60_complexCoefficients_fractional_real : rule60_complexCoefficients.HoldsF .real := rule60_complexCoefficients_linear Laws.real

theorem rule60_complexCoefficients_fractional_complex : rule60_complexCoefficients.HoldsF .complex := rule60_complexCoefficients_linear Laws.complex

end OSR.Rubi.S1_2_2_4
