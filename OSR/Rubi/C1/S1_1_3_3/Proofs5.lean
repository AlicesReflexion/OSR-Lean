module

public import OSR.Rubi.C1.S1_1_3_3.Stated4
public import OSR.Toolkit.AppellF1Calc
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b xⁿ)^p (c + d xⁿ)^q dx = a^p c^q x F₁(1/n; -p, -q; 1/n + 1; -b xⁿ/a, -d xⁿ/c)`. -/

namespace OSR.Rubi.S1_1_3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule66_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule66_nondegenerate.conditions rule66_nondegenerate.body rule66_nondegenerate.result := by
  intro env hcs t hF
  simp [rule66_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨-, -, ha, hc, a0, -, n0, -, c0, -, -, hp', hq', hB'⟩ := hcs
  have hp := H.exponent (l := a) (p := p) ha hp'
  have hq := H.exponent (l := c) (p := q) hc hq'
  have hB : ¬NonposInt (n⁻¹) :=
    hB'.elim (fun h => Hyp2F1Calc.not_nonposInt_of h.2) fun h => H.pos _ h.2
  obtain ⟨⟨hF3, hF2⟩, -, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p3 := hF3.self_of_nhds
  have t0 := K.ne_zero _ _ p3
  refine ⟨⟨⟨(AppellF1Calc.factor K H A a0 hp p2).2.1, (AppellF1Calc.factor K H A c0 hq p4).2.1⟩, ⟨.inl n0, ⟨hF3, .inl a0⟩, hF3, .inl c0⟩, (hF2.and hF4).mono fun v hv =>
      ⟨by ring, hB, (AppellF1Calc.factor K H A a0 hp hv.1).1, (AppellF1Calc.factor K H A c0 hq hv.2).1⟩⟩, ?_⟩
  have h := AppellF1Calc.binom K H A (w := fun v => P.pow v n) (y := fun v => v) (σ := n)
    a0 c0 hp hq hB p2 p4 ((hasDerivAt_id' t).congr_deriv (by field_simp)) (K.hasDerivAt_var p3)
    (by field_simp)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rule66_nondegenerate_v2fractional_real : CRule.HoldsFX rule66_nondegenerate.heads rule66_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => rule66_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [rule66_nondegenerate.heads, rule66.heads]) hE)⟩

theorem rule66_nondegenerate_v2fractional_complex : CRule.HoldsFX rule66_nondegenerate.heads rule66_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => rule66_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [rule66_nondegenerate.heads, rule66.heads]) hE)⟩

end

end OSR.Rubi.S1_1_3_3
