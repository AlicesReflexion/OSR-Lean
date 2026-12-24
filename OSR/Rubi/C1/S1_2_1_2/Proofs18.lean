module

public import OSR.Rubi.C1.S1_2_1_2.Stated6
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule130_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule130_complexCoefficients.conditions listRule130_complexCoefficients.body listRule130_complexCoefficients.result listRule130_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule130_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, Hr, -⟩ := hc
  have hn1 : c * (a + c * x ^ 2) ≠ 0 := by
    rw [show c * (a + c * x ^ 2) = c * (a + c * x ^ 2) by ring]
    exact mul_ne_zero (H4) (hF)
  have hn2 : c * x - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : -1 * I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : c * x + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))))
  refine ⟨⟨⟨Hr, hn3⟩, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)))
  have hs1 := L.root_sq _ Hr
  generalize I.root (-1 * a * c) 2 = X1 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : -1 * X1 + c * x = D1 at *
  generalize eD2 : X1 + c * x = D2 at *
  generalize eD3 : X1 ^ 2 / -c + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule130_complexCoefficients_fractional_real : listRule130_complexCoefficients.HoldsF .real := listRule130_complexCoefficients_linear Laws.real

theorem listRule130_complexCoefficients_fractional_complex : listRule130_complexCoefficients.HoldsF .complex := listRule130_complexCoefficients_linear Laws.complex

theorem listRule125_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule125_complexCoefficients.conditions listRule125_complexCoefficients.body listRule125_complexCoefficients.result listRule125_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule125_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, -, ha, -, -, -, h4, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h5 := L.root_sq _ h4
  have h6 := (L.root_of_pos _ ha).1
  have h7 := L.root_sq _ h6
  have h8 := L.root_lt _ ha
  generalize I.root (-1 * c) 2 = r at *
  generalize I.root a 2 = s at *
  have h9 : a + c * x ^ 2 = (s + r * x) * (s + -1 * r * x) := by
    linear_combination -h7 + x ^ 2 * h5
  rw [h9] at h2 ⊢
  have h12 := L.conj (s + r * x) (s + -1 * r * x) s s p (.inr ⟨h8, h8⟩) (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h2
  exact ⟨⟨⟨h1, ⟨h6, h4⟩, h13⟩, ⟨h6, h4⟩, h14⟩, by rw [h12.2 h2]; ring⟩

theorem listRule125_complexCoefficients_fractional_real : listRule125_complexCoefficients.HoldsF .real := listRule125_complexCoefficients_linear NearLaws.real

theorem listRule125_complexCoefficients_fractional_complex : listRule125_complexCoefficients.HoldsF .complex := listRule125_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_2_1_2
