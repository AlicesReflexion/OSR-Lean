module

public import OSR.Rubi.C1.S1_2_2_1.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule12_complexCoefficients.conditions rule12_complexCoefficients.body rule12_complexCoefficients.result rule12_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨hq, ha, hd, -⟩ := hc
  obtain ⟨h1, h0⟩ := hF
  have h6 : a + c * x ^ 4 = a * ((1 + e * x ^ 2 * d⁻¹) * (1 + -1 * e * x ^ 2 * d⁻¹)) := by
    field_simp
    linear_combination x ^ 4 * hq
  rw [h6] at h1 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_scale _ _ ha h1
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_conj (1 + e * x ^ 2 * d⁻¹) (1 + -1 * e * x ^ 2 * d⁻¹) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  rw [h10, h12.2 h9] at h0 ⊢
  have h15 := left_ne_zero_of_mul h0
  have h16 := left_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h17 := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h18 : d + e * x ^ 2 = d * I.root (1 + e * x ^ 2 * d⁻¹) 2 ^ 2 := by
    rw [L.root_sq _ h13]; field_simp
  rw [h18]
  exact ⟨⟨⟨hd, h13⟩, ⟨hd, h14⟩, h17⟩, ⟨(L.root_of_pos a ha).1, h15⟩, by field_simp⟩

theorem rule12_complexCoefficients_fractional_real : rule12_complexCoefficients.HoldsF .real := rule12_complexCoefficients_linear NearLaws.real

theorem rule12_complexCoefficients_fractional_complex : rule12_complexCoefficients.HoldsF .complex := rule12_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_2_2_1
