module

public import OSR.Rubi.C1.S1_1_3_7.Stated7
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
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
  refine ⟨⟨⟨⟨H4, Or.inr (Hp _)⟩, H7, H8⟩, ⟨H4, Or.inr (Hp _)⟩, H7, H8⟩,
      ⟨⟨⟨H4, Or.inr (Hp _)⟩, ⟨H4, Or.inr (Hp _)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩, ⟨H4, Or.inr (Hp _)⟩,
      ⟨H4, Or.inr (Hp _)⟩, mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩,
      ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (Hp _))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

theorem rule36_complexCoefficients_fractional_real : rule36_complexCoefficients.HoldsF .real := rule36_complexCoefficients_linear Laws.real

theorem rule36_complexCoefficients_fractional_complex : rule36_complexCoefficients.HoldsF .complex := rule36_complexCoefficients_linear Laws.complex

end OSR.Rubi.S1_1_3_7
