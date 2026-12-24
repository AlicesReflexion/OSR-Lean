module

public import OSR.Rubi.C9.S9_3.Stated7
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S9_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule59_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule59_complexCoefficients.conditions rule59_complexCoefficients.body rule59_complexCoefficients.result rule59_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule59_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "v" = v at *
  obtain ⟨H1, H2, ⟨H3, Hr⟩, -⟩ := hc
  have hq_1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ Hr]; field_simp
  have hn2 : v - I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => hF (by
    linear_combination (b * (v + I.root (-1 * a * b⁻¹) 2)) * h + 1 * hq_1)
  have hx1 : I.root (-1 * a
      * b⁻¹) 2 ≠ 0 := (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2))))
  have hn3 : 1 + -1 * v * (I.root (-1 * a * b⁻¹) 2)⁻¹ ≠ 0 := by
    rw [show 1 + -1 * v * (I.root (-1 * a * b⁻¹) 2)⁻¹ = ((-1) * (v - I.root (-1 * a
        * b⁻¹) 2)) / (I.root (-1 * a
        * b⁻¹) 2) by (generalize I.root (-1 * a * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2)))))
  have hn5 : v + I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => hF (by
    linear_combination (b * (v - I.root (-1 * a * b⁻¹) 2)) * h + 1 * hq_1)
  have hn6 : 1 + v * (I.root (-1 * a * b⁻¹) 2)⁻¹ ≠ 0 := by
    rw [show 1 + v * (I.root (-1 * a * b⁻¹) 2)⁻¹ = ((v + I.root (-1 * a * b⁻¹) 2)) / (I.root (-1
        * a * b⁻¹) 2) by (generalize I.root (-1 * a * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn5) ((L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2)))))
  refine ⟨⟨⟨⟨⟨H2, Hr⟩,
      (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2))))⟩, hn3⟩, ⟨⟨H2, Hr⟩, (L.root_ne Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2))))⟩, hn6⟩, ⟨mul_ne_zero (by norm_num) (H1), mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hs1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.root (-1 * a * b⁻¹) 2 = X1 at *
  obtain rfl : a = -(b * X1 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * v * X1⁻¹ = D1 at *
  generalize eD2 : 1 + v * X1⁻¹ = D2 at *
  generalize eD3 : (-(b * X1 ^ 2)) + b * v ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule59_complexCoefficients_fractional_real : rule59_complexCoefficients.HoldsF .real := rule59_complexCoefficients_linear Laws.real

theorem rule59_complexCoefficients_fractional_complex : rule59_complexCoefficients.HoldsF .complex := rule59_complexCoefficients_linear Laws.complex

end OSR.Rubi.S9_3
