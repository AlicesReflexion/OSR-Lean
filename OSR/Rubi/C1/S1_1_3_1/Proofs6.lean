module

public import OSR.Rubi.C1.S1_1_3_1.Stated4
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b xⁿ)^p dx` for `a > 0`, with `₂F₁(-p, 1/n; 1/n + 1; -b xⁿ/a)`. -/

namespace OSR.Rubi.S1_1_3_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule43_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule43_nondegenerate.conditions rule43_nondegenerate.body rule43_nondegenerate.result := by
  intro env hcs t hF
  simp [rule43_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  have hp : ∀ k : ℤ, p ≠ k := by tauto
  have ha : I.lt 0 a := by
    rcases hcs.2.2.2.1 with ⟨k, hk⟩ | h
    · exact absurd hk (hp k)
    · exact h
  have hn : n ≠ 0 := by tauto
  have hB' := Hyp2F1Calc.not_nonposInt_of (𝕜 := 𝕜) (p := n⁻¹) hcs.2.1.2
  have ha0 := (H.inv_pos a ha).2
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have t0 := K.ne_zero _ _ p1
  refine ⟨⟨(H.split A ha p2).2.1, ⟨.inl hn, hF1, .inl ha0⟩,
    hF2.mono fun v hv => (H.binom_dom A ha hp hB' rfl hv).1⟩, ?_⟩
  have h := H.binom A (w := fun v => P.pow v n) (y := fun v => v) (ρ := n * t⁻¹)
    ha hp hB' rfl p2 ((K.hasDerivAt_var p1).congr_deriv (by ring))
    ((hasDerivAt_id' t).congr_deriv (by field_simp))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rule43_nondegenerate_v2fractional_real : CRule.HoldsFX rule43_nondegenerate.heads rule43_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule43_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule43_nondegenerate.heads, rule43.heads]) hE)⟩

theorem rule43_nondegenerate_v2fractional_complex : CRule.HoldsFX rule43_nondegenerate.heads rule43_nondegenerate .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule43_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule43_nondegenerate.heads, rule43.heads]) hE)⟩

end

end OSR.Rubi.S1_1_3_1
