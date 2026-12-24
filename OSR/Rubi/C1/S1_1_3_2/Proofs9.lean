module

public import OSR.Rubi.C1.S1_1_3_2.Stated4
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Hypergeometric2F1Range
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (c x)^m (a + b xⁿ)^p dx` for `a > 0`, with `₂F₁(-p, (m+1)/n; (m+1)/n + 1; -b xⁿ/a)`. -/

namespace OSR.Rubi.S1_1_3_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `₂F₁` of a binomial, for an exponent that is a natural number or not an integer. -/
theorem rule103_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule103.conditions rule103.body rule103.result := by
  intro env hcs t hF
  simp [rule103, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨h1, h2, h0, hB, hn⟩ := hcs
  have hr := Hyp2F1Calc.BinomRange.of H h0 h1 h2
  have hB' := H.not_nonposInt_of_or (hB.imp (·.2) (·.2))
  have hm : m + 1 ≠ 0 := left_ne_zero_of_mul (Hyp2F1Calc.ne_zero_of_not_nonposInt hB')
  obtain ⟨hF1, hF3, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have p3 := hF3.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have hc : c ≠ 0 := left_ne_zero_of_mul u0
  have t0 := K.ne_zero _ _ p3
  refine ⟨⟨⟨⟨(H.range_split K A hr p2).2.1, hF1.mono fun v hv => K.defined_add_one hv⟩,
    .inl ⟨hc, hm⟩⟩, ⟨.inl hn, hF3, .inl h0⟩,
    hF2.mono fun v hv => (H.range_dom K A hr hB' rfl hv).1⟩, ?_⟩
  have h := (H.range_binom K A (w := fun v => P.pow v n) (y := fun v => P.pow (c * v) (m + 1))
    (ρ := n * t⁻¹) hr hB' rfl p2 ((K.hasDerivAt_var p3).congr_deriv (by ring))
    ((K.hasDerivAt_scale (K.defined_add_one p1)).congr_deriv (by field_simp))).mul_const
      ((m + 1)⁻¹ * c⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rule103_v2fractional_real : CRule.HoldsFX rule103.heads rule103 .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule103_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule103.heads]) hE)⟩

theorem rule103_v2fractional_complex : CRule.HoldsFX rule103.heads rule103 .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule103_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule103.heads]) hE)⟩

end

end OSR.Rubi.S1_1_3_2
