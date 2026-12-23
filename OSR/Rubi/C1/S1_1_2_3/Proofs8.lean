module

public import OSR.Rubi.C1.S1_1_2_3.Stated6
public import OSR.Toolkit.AppellF1Calc
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^p (c + d x²)^q dx = a^p c^q x F₁(1/2; -p, -q; 3/2; -b x²/a, -d x²/c)`. -/

namespace OSR.Rubi.S1_1_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule58_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule58_nondegenerate.conditions rule58_nondegenerate.body rule58_nondegenerate.result := by
  intro env hcs t hF
  simp [rule58_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨-, ha, hc, a0, -, -, c0, -, -, hp', hq'⟩ := hcs
  have hp := H.exponent (l := a) (p := p) ha hp'
  have hq := H.exponent (l := c) (p := q) hc hq'
  have hB : ¬NonposInt (2⁻¹ : 𝕜) := Hyp2F1Calc.half_not_nonposInt (by field_simp)
  obtain ⟨hF2, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  refine ⟨⟨⟨(AppellF1Calc.factor K H A a0 hp p2).2.1, (AppellF1Calc.factor K H A c0 hq p4).2.1⟩, ⟨.inl a0, .inl c0⟩, (hF2.and hF4).mono fun v hv =>
    ⟨by field_simp; norm_num, hB, (AppellF1Calc.factor K H A a0 hp hv.1).1,
      (AppellF1Calc.factor K H A c0 hq hv.2).1⟩⟩, ?_⟩
  have h := AppellF1Calc.binom K H A (w := fun v => v ^ 2) (y := fun v => v) (σ := 2)
    a0 c0 hp hq hB p2 p4 ((hasDerivAt_id' t).congr_deriv (by field_simp)) (hasDerivAt_pow 2 t)
    (by push_cast; ring)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rule58_nondegenerate_v2fractional_real : CRule.HoldsFX rule58_nondegenerate.heads rule58_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => rule58_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [rule58_nondegenerate.heads, rule58.heads]) hE)⟩

theorem rule58_nondegenerate_v2fractional_complex : CRule.HoldsFX rule58_nondegenerate.heads rule58_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => rule58_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [rule58_nondegenerate.heads, rule58.heads]) hE)⟩

end

end OSR.Rubi.S1_1_2_3
