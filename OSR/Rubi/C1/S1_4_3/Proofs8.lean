module

public import OSR.Rubi.C1.S1_4_3.Stated6
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_4_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule36_complexCoefficients.conditions rule36_complexCoefficients.body rule36_complexCoefficients.result rule36_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule36_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, ⟨H6, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, H8⟩ := hF
  have hq_1 : a * P.pow (b * a⁻¹) 3⁻¹ ^ 3 = b := by
    rw [L.pow_root (p := 3⁻¹) (Hp _) 3 (by norm_num)]; field_simp
  have hn1 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => H8 (by linear_combination (c + d * x) * h)
  have hn2 := L.of_root_ne H7 hn1
  have hn3 : -a - b * x ^ 3 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x ^ 3) 2 * h + 1 * L.root_sq _ H7)
  have hn6 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => H1 (by
    linear_combination ((b * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) ^ 2 * (P.pow (b * a⁻¹) 3⁻¹ ^ 4
        * c ^ 4 + 2 * P.pow (b * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2
        * d ^ 2 - 4 * P.pow (b * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * h + -(c ^ 3 * (P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * a * c ^ 3 - 20 * a * d ^ 3 + b * c ^ 3)) * hq_1 + ((-a + b
        * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d - 2 * d ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 4 * c ^ 4 + 2 * P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 * d ^ 2 - 4 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * L.root_sq _ H7)
  have hn7 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : P.pow (b * a⁻¹) 3⁻¹ * c - d * I.root 3 2 - d ≠ 0 := fun h => hn7 (by
    linear_combination (P.pow (b * a⁻¹) 3⁻¹ * c + d * I.root 3 2 - d) * h + d ^ 2
        * L.root_sq _ (L.root_ofNat 3))
  have hn9 : (1 + I.root 3 2) * d + -1 * c * P.pow (b
      * a⁻¹) 3⁻¹ ≠ 0 := fun h => hn8 (by linear_combination -h)
  refine ⟨⟨⟨H7, hn4⟩, ⟨(L.root_ofNat 3), H4, Or.inr (Hp _)⟩, H7, H8⟩, ⟨⟨⟨H4,
      Or.inr (Hp _)⟩, ⟨(L.root_ofNat 3), H4, Or.inr (Hp _)⟩, hn9⟩,
      ⟨(L.root_ofNat 3), H4, Or.inr (Hp _)⟩, hn9⟩, ?_⟩
  have hn10 : c + d * x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 3) 2 * h)
  have hn11 : c + d * x ≠ 0 := fun h => hn10 (by linear_combination h)
  generalize I.root (a + b * x ^ 3) 2 = X1 at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = X2 at *
  generalize I.root 3 2 = X3 at *
  generalize eD1 : (1 + X3) * d + -1 * c * X2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule36_complexCoefficients_fractional_real : rule36_complexCoefficients.HoldsF .real := rule36_complexCoefficients_linear NearLaws.real

theorem rule36_complexCoefficients_fractional_complex : rule36_complexCoefficients.HoldsF .complex := rule36_complexCoefficients_linear NearLaws.complex

theorem rule45_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule45_complexCoefficients.conditions rule45_complexCoefficients.body rule45_complexCoefficients.result rule45_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule45_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, ⟨H9, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H10, H11⟩ := hF
  have hq_1 : a * P.pow (b * a⁻¹) 3⁻¹ ^ 3 = b := by
    rw [L.pow_root (p := 3⁻¹) (Hp _) 3 (by norm_num)]; field_simp
  have hn1 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => H11 (by linear_combination (c + d * x) * h)
  have hn2 := L.of_root_ne H10 hn1
  have hn3 : -a - b * x ^ 3 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x ^ 3) 2 * h + 1 * L.root_sq _ H10)
  have hn6 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => H2 (by
    linear_combination ((b * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) ^ 2 * (P.pow (b * a⁻¹) 3⁻¹ ^ 4
        * c ^ 4 + 2 * P.pow (b * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2
        * d ^ 2 - 4 * P.pow (b * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * h + -(c ^ 3 * (P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * a * c ^ 3 - 20 * a * d ^ 3 + b * c ^ 3)) * hq_1 + ((-a + b
        * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d - 2 * d ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 4 * c ^ 4 + 2 * P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 * d ^ 2 - 4 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * L.root_sq _ H10)
  have hn7 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : P.pow (b * a⁻¹) 3⁻¹ * c - d * I.root 3 2 - d ≠ 0 := fun h => hn7 (by
    linear_combination (P.pow (b * a⁻¹) 3⁻¹ * c + d * I.root 3 2 - d) * h + d ^ 2
        * L.root_sq _ (L.root_ofNat 3))
  have hn9 : (1 + I.root 3 2) * d + -1 * c * P.pow (b
      * a⁻¹) 3⁻¹ ≠ 0 := fun h => hn8 (by linear_combination -h)
  refine ⟨⟨⟨H10, hn4⟩, ⟨(L.root_ofNat 3), H7, Or.inr (Hp _)⟩, H10, H11⟩,
      ⟨⟨⟨(L.root_ofNat 3), H7, Or.inr (Hp _)⟩, ⟨(L.root_ofNat 3), H7,
      Or.inr (Hp _)⟩, hn9⟩, ⟨(L.root_ofNat 3), H7, Or.inr (Hp _)⟩, hn9⟩, ?_⟩
  have hn10 : c + d * x ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x ^ 3) 2 * h)
  have hn11 : c + d * x ≠ 0 := fun h => hn10 (by linear_combination h)
  generalize I.root (a + b * x ^ 3) 2 = X1 at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = X2 at *
  generalize I.root 3 2 = X3 at *
  generalize eD1 : (1 + X3) * d + -1 * c * X2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule45_complexCoefficients_fractional_real : rule45_complexCoefficients.HoldsF .real := rule45_complexCoefficients_linear NearLaws.real

theorem rule45_complexCoefficients_fractional_complex : rule45_complexCoefficients.HoldsF .complex := rule45_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_4_3
