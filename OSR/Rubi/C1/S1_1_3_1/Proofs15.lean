module

public import OSR.Rubi.C1.S1_1_3_1.Stated7
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P)
    (hpow : ∀ u : 𝕜, I.rootDefined u 2 → u ≠ 0 → P.powDefined u 3⁻¹) :
    AntiderivRecHoldsF I P "x" rule5_complexCoefficients.conditions rule5_complexCoefficients.body rule5_complexCoefficients.result rule5_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule5_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, ⟨Ha, -⟩, Hb, -⟩ := hc
  have Hg1 := hpow _ Ha H1
  have Hg2 := hpow _ Hb H2
  have hn1 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
        * x ^ 2) * h + -x ^ 3
        * L.pow_root (p := 3⁻¹) Hg2 3 (by norm_num) + -1 * L.pow_root (p := 3⁻¹) Hg1 3 (by norm_num))
  have hn2 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ + P.pow b 3⁻¹ * x) * h + -x ^ 3
        * L.pow_root (p := 3⁻¹) Hg2 3 (by norm_num) + -1 * L.pow_root (p := 3⁻¹) Hg1 3 (by norm_num))
  have hn4 : P.pow a 3⁻¹ ^ 2 + -1 * P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨Or.inr Hg1, Or.inr Hg2⟩, hn2⟩,
      ⟨Or.inr Hg1, Or.inr Hg2⟩, ⟨⟨Or.inr Hg1,
      Or.inr Hg1, Or.inr Hg2⟩, Or.inr Hg2⟩, hn4⟩,
      ⟨⟨Or.inr Hg1,
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne Hg1)))⟩,
      Or.inr Hg1,
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne Hg1)))⟩, ?_⟩
  have hx1 : P.pow b 3⁻¹ ≠ 0 := (L.pow_ne Hg2)
  have hx2 : P.pow a 3⁻¹ ≠ 0 := (L.pow_ne Hg1)
  have hs1 := L.pow_root (p := 3⁻¹) Hg1 3 (by norm_num)
  have hs2 := L.pow_root (p := 3⁻¹) Hg2 3 (by norm_num)
  generalize P.pow a 3⁻¹ = X1 at *
  generalize P.pow b 3⁻¹ = X2 at *
  obtain rfl : a = X1 ^ 3 := by linear_combination -hs1
  obtain rfl : b = X2 ^ 3 := by linear_combination -hs2
  generalize eD1 : X1 + X2 * x = D1 at *
  generalize eD2 : X1 ^ 2 + -1 * X1 * X2 * x + X2 ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : (X1 ^ 3) + (X2 ^ 3) * x ^ 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule5_complexCoefficients_fractional_real : rule5_complexCoefficients.HoldsF .real :=
  rule5_complexCoefficients_linear Laws.real fun _ h h0 => Or.inl (lt_of_le_of_ne h.2 (Ne.symm h0))

theorem rule5_complexCoefficients_fractional_complex : rule5_complexCoefficients.HoldsF .complex :=
  rule5_complexCoefficients_linear Laws.complex fun _ h h0 => Or.inl (h.2.resolve_right h0)

theorem rule29_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29_complexCoefficients.conditions rule29_complexCoefficients.body rule29_complexCoefficients.result rule29_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule29_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, ⟨H3, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, Or.inr (Hp _)⟩, H4, H5⟩, ⟨H1, Or.inr (Hp _)⟩, H4, H5⟩, ?_⟩
  ring

theorem rule29_complexCoefficients_fractional_real : rule29_complexCoefficients.HoldsF .real := rule29_complexCoefficients_linear Laws.real

theorem rule29_complexCoefficients_fractional_complex : rule29_complexCoefficients.HoldsF .complex := rule29_complexCoefficients_linear Laws.complex

end OSR.Rubi.S1_1_3_1
