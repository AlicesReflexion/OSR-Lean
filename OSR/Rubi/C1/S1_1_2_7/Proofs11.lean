module

public import OSR.Rubi.C1.S1_1_2_7.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule64_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule64_complexCoefficients.conditions rule64_complexCoefficients.body rule64_complexCoefficients.result rule64_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule64_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hs, ha0, ⟨-, h4⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + r * x) * (1 + -1 * r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 ⊢
  obtain ⟨h8, h9, h10⟩ := L.scale _ _ p hs h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + r * x) (1 + -1 * r * x) 1 1 p (.inr ⟨h11, h11⟩) (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  exact ⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h8, by rw [h10, h12.2 h9]; ring⟩

theorem rule64_complexCoefficients_fractional_real : rule64_complexCoefficients.HoldsF .real := rule64_complexCoefficients_linear NearLaws.real

theorem rule64_complexCoefficients_fractional_complex : rule64_complexCoefficients.HoldsF .complex := rule64_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_1_2_7
