module

public import OSR.Rubi.C1.S1_2_2_7.Stated8
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule12_complexCoefficients.conditions rule12_complexCoefficients.body rule12_complexCoefficients.result rule12_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨h5, -⟩, -, -, -, -, -, -, -, -, -, h0⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h2
  refine ⟨⟨⟨h1, h4⟩, h5, h1, h2⟩, ⟨⟨h5, h5, h0⟩, h5, h0⟩, ?_⟩
  generalize I.root (-1 * a * c) 2 = s at *
  generalize I.root (a + c * x ^ 4) 2 = X at *
  generalize eA : d + e * x ^ 2 = A' at *
  generalize eB : a * e + -1 * d * s = B' at *
  field_simp
  subst eA eB
  ring

theorem rule12_complexCoefficients_fractional_real : rule12_complexCoefficients.HoldsF .real := rule12_complexCoefficients_linear NearLaws.real

theorem rule12_complexCoefficients_fractional_complex : rule12_complexCoefficients.HoldsF .complex := rule12_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_2_2_7
