module

public import OSR.Rubi.C1.S1_1_2_1.Stated4
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^p dx = a^p x ₂F₁(-p, 1/2; 3/2; -b x²/a)` for `a > 0`: with `z = -b x²/a`,
`1 - z = (a + b x²)/a`. -/

namespace OSR.Rubi.S1_1_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule31_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule31.conditions rule31.body rule31.result := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hp, ha, hb, hp0⟩ := hcs
  have ha0 := (H.inv_pos a ha).2
  have hp' : ∀ k : ℤ, p ≠ k := fun k hk => hp (2 * k) (by rw [hk]; push_cast; ring)
  have key : ∀ v, P.powDefined (a + b * v ^ 2) p → _ := fun v hv =>
    H.comp (a := -p) (b := 2⁻¹) (c := 2⁻¹ + 1) (p := p) (z := fun v => -(b * v ^ 2 * a⁻¹)) (t := v)
      (Hyp2F1Calc.half_not_nonposInt (by field_simp)) rfl (by ring) hp'
      (by have := (H.split A ha hv).1; convert this using 1; field_simp; ring)
      (((hasDerivAt_pow 2 v).const_mul b).mul_const a⁻¹).fun_neg
  obtain ⟨h1, F', h2, h3⟩ := key t hF.self_of_nhds
  obtain ⟨-, d1, e1⟩ := H.split A ha hF.self_of_nhds
  refine ⟨⟨d1, Or.inl ha0, hF.mono fun v hv => (key v hv).1⟩,
    (((hasDerivAt_id' t).const_mul (P.pow a p)).fun_mul h2).congr_deriv ?_⟩
  have e2 : 1 - -(b * t ^ 2 * a⁻¹) = a⁻¹ * (a + b * t ^ 2) := by field_simp; ring
  rw [e2] at h3
  rw [e1]
  have h20 : (2 : 𝕜) * 2⁻¹ = 1 := by field_simp
  push_cast
  linear_combination (2 * P.pow a p) * h3 +
    P.pow a p * (P.pow (a⁻¹ * (a + b * t ^ 2)) p - F (-p) 2⁻¹ (2⁻¹ + 1) (-(b * t ^ 2 * a⁻¹))) * h20

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule31_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule31.heads]) hE)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule31_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule31.heads]) hE)⟩

end

end OSR.Rubi.S1_1_2_1
