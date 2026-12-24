module

public import OSR.Rubi.C1.S1_2_2_7.Stated6
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule22_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22_complexCoefficients.conditions rule22_complexCoefficients.body rule22_complexCoefficients.result rule22_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule22_complexCoefficients_fractional_real : rule22_complexCoefficients.HoldsF .real := rule22_complexCoefficients_linear Laws.real

theorem rule22_complexCoefficients_fractional_complex : rule22_complexCoefficients.HoldsF .complex := rule22_complexCoefficients_linear Laws.complex

theorem listRule16_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule16_complexCoefficients.conditions listRule16_complexCoefficients.body listRule16_complexCoefficients.result listRule16_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule16_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule16_complexCoefficients_fractional_real : listRule16_complexCoefficients.HoldsF .real := listRule16_complexCoefficients_linear Laws.real

theorem listRule16_complexCoefficients_fractional_complex : listRule16_complexCoefficients.HoldsF .complex := listRule16_complexCoefficients_linear Laws.complex

end OSR.Rubi.S1_2_2_7
