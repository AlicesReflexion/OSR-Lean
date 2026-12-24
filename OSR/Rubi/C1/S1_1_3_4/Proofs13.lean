module

public import OSR.Rubi.C1.S1_1_3_4.Stated6
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule48_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule48_complexCoefficients.conditions rule48_complexCoefficients.body rule48_complexCoefficients.result rule48_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule48_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, hq, ha, hb, hc0, hd, ⟨-, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (d * c⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨h1, h2⟩ := hF
  have h3 := Hp 3⁻¹
  have h4 := L.pow_root h3 3 (by norm_num)
  have h7 := L.pow_ne h3
  generalize P.pow (d * c⁻¹) 3⁻¹ = q at *
  obtain rfl : d = c * q ^ 3 := by rw [h4]; field_simp
  obtain rfl : a = -(8 * b) / q ^ 3 := (eq_div_iff (pow_ne_zero 3 h7)).2 (mul_left_cancel₀ hc0 (by linear_combination hq))
  generalize I.root (c + c * q ^ 3 * x ^ 3) 2 = X at *
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h2
  have e1 : -(8 * b) / q ^ 3 + b * x ^ 3 =
      -b * ((2 + -1 * q * x) * (4 + 2 * q * x + q ^ 2 * x ^ 2)) / q ^ 3 := by field_simp; ring
  rw [e1] at h8
  have h10 := (div_ne_zero_iff.1 h8).1
  obtain ⟨-, h11⟩ := mul_ne_zero_iff.1 h10
  obtain ⟨h12, h13⟩ := mul_ne_zero_iff.1 h11
  have e2 : 8 * c + -1 * (c * q ^ 3) * x ^ 3 =
      c * ((2 + -1 * q * x) * (4 + 2 * q * x + q ^ 2 * x ^ 2)) := by ring
  have h4b : (4 : 𝕜) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have h12b : (12 : 𝕜) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  refine ⟨⟨⟨h1, mul_ne_zero (e2 ▸ mul_ne_zero hc0 h11) h9⟩, ⟨⟨hc0, Or.inr h3⟩, ⟨⟨hc0, Or.inr h3⟩,
      h1⟩, mul_ne_zero h12 h9⟩,
    ⟨⟨hc0, Or.inr h3⟩, hc0, Or.inr h3⟩, ⟨⟨⟨hc0, Or.inr h3⟩, hc0, Or.inr h3⟩, h1⟩,
        mul_ne_zero h13 h9⟩,
    ⟨⟨⟨⟨hc0, Or.inr h3⟩, h4b⟩, ⟨hc0, Or.inr h3⟩, h12b⟩, mul_ne_zero h12b hc0⟩, ?_⟩
  rw [e1, e2]
  generalize eA : 2 + -1 * q * x = A at *
  generalize eB : 4 + 2 * q * x + q ^ 2 * x ^ 2 = B at *
  field_simp
  subst eA eB
  ring

theorem rule48_complexCoefficients_fractional_real : rule48_complexCoefficients.HoldsF .real := rule48_complexCoefficients_linear NearLaws.real

theorem rule48_complexCoefficients_fractional_complex : rule48_complexCoefficients.HoldsF .complex := rule48_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_1_3_4
