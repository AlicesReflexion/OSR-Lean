module

public import OSR.Rubi.C1.S1_1_2_4.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule54_complexCoefficients_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule54_complexCoefficients.conditions rule54_complexCoefficients.body rule54_complexCoefficients.result rule54_complexCoefficients.integrals := by
  refine L.reduction_near (derivative% rule54_complexCoefficients) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule54_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.half_pow (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H7 hn3)) (hn2)
  have hn5 : b * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show b * I.root (c + d * x ^ 2) 2 = b * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne H7 hn3))
  have hn6 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x ^ 2) 2 * h)
  have hn7 := L.of_root_ne H6 hn6
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨H6, Or.inr hp1.1, hn4⟩, ⟨⟨⟨H6, H7, hn5⟩, H3⟩, fun _ => hn8, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hs1 := L.root_sq _ H6
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule54_complexCoefficients_fractional_real : rule54_complexCoefficients.HoldsF .real := rule54_complexCoefficients_reduction Laws.real .real

theorem rule54_complexCoefficients_fractional_complex : rule54_complexCoefficients.HoldsF .complex := rule54_complexCoefficients_reduction Laws.complex .complex

end OSR.Rubi.S1_1_2_4
