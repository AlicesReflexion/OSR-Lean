module

public import OSR.Rubi.C1.S1_1_3_1.Stated4
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Hypergeometric2F1Range
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b xⁿ)^p dx` for `a > 0`, with `₂F₁(-p, 1/n; 1/n + 1; -b xⁿ/a)`. -/

namespace OSR.Rubi.S1_1_3_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `₂F₁` of a binomial, for an exponent that is a natural number or not an integer. -/
theorem rule43_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule43.conditions rule43.body rule43.result := by
  intro env hcs t hF
  simp [rule43, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨h1, h2, h0, hB, hn⟩ := hcs
  have hr := Hyp2F1Calc.BinomRange.of H h0 h1 h2
  have hB' := H.not_nonposInt_of_or (hB.imp (·.2) (·.2))
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have t0 := K.ne_zero _ _ p1
  refine ⟨⟨(H.range_split K A hr p2).2.1, ⟨.inl hn, hF1, .inl h0⟩,
    hF2.mono fun v hv => (H.range_dom K A hr hB' rfl hv).1⟩, ?_⟩
  have h := H.range_binom K A (w := fun v => P.pow v n) (y := fun v => v) (ρ := n * t⁻¹)
    hr hB' rfl p2 ((K.hasDerivAt_var p1).congr_deriv (by ring))
    ((hasDerivAt_id' t).congr_deriv (by field_simp))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule43_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule43.heads]) hE)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule43_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule43.heads]) hE)⟩

end

end OSR.Rubi.S1_1_3_1
