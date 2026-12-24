module

public import OSR.Rubi.C1.S1_1_3_4.Stated7
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule53_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule53_complexCoefficients.conditions rule53_complexCoefficients.body rule53_complexCoefficients.result rule53_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule53_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, ⟨hs, hs0⟩, ha, hb, -, -, ⟨-, Hr⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := Hr
  have h4 := L.root_sq _ h3
  generalize I.root (-1 * a * b⁻¹) 2 = r at *
  generalize I.root (c + d * x ^ 4) 2 = X at *
  generalize I.ext.fn "s" [a, b] = s at *
  have h5 : a = -b * r ^ 2 := by rw [h4]; field_simp
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h2
  have e1 : a + b * x ^ 4 = -b * ((r + x ^ 2) * (r + -1 * x ^ 2)) := by linear_combination h5
  rw [e1] at h8
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h8)
  have e2 : s * r + s * x ^ 2 = s * (r + x ^ 2) := by ring
  have e3 : s * r + -1 * s * x ^ 2 = s * (r + -1 * x ^ 2) := by ring
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  rw [e1, e2, e3]
  refine ⟨⟨⟨⟨⟨⟨hs, hb, h3⟩, hs⟩, h1⟩, mul_ne_zero (mul_ne_zero hs0 h10) h9⟩,
    ⟨⟨⟨hs, hb, h3⟩, hs⟩, h1⟩, mul_ne_zero (mul_ne_zero hs0 h11) h9⟩, ⟨⟨hs, h2b⟩, hs, h2b⟩, ?_⟩
  generalize eA : r + x ^ 2 = A at *
  generalize eB : r + -1 * x ^ 2 = B at *
  field_simp
  subst eA eB
  ring

theorem rule53_complexCoefficients_v2fractional_real : CRule.HoldsFX rule53_complexCoefficients.heads rule53_complexCoefficients .real :=
  ⟨by simp [Supported, rule53_complexCoefficients.heads],
    fun E _ => rule53_complexCoefficients_linear (NearLaws.realWith E)⟩

theorem rule53_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule53_complexCoefficients.heads rule53_complexCoefficients .complex :=
  ⟨by simp [Supported, rule53_complexCoefficients.heads],
    fun E _ => rule53_complexCoefficients_linear (NearLaws.complexWith E)⟩

end OSR.Rubi.S1_1_3_4
