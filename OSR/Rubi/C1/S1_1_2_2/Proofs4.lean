module

public import OSR.Rubi.C1.S1_1_2_2.Stated3
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (c x)^m (a + b x²)^p dx` for `a > 0`, with `₂F₁(-p, (m+1)/2; (m+3)/2; -b x²/a)`. -/

namespace OSR.Rubi.S1_1_2_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule39_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule39_nondegenerate.conditions rule39_nondegenerate.body rule39_nondegenerate.result := by
  intro env hcs t hF
  simp [rule39_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  have ha : I.lt 0 a := by
    rcases hcs.2.1 with ⟨k, hk⟩ | h
    · exact absurd hk (hcs.2.2.2.2.2.2.2.2.1 k)
    · exact h
  have hc : c ≠ 0 := by tauto
  have hp : ∀ k : ℤ, p ≠ k := by tauto
  have hB : ∀ k : ℤ, (m + 1) * 2⁻¹ ≠ k := by tauto
  have hm : m + 1 ≠ 0 := fun h => hB 0 (by rw [h]; simp)
  have hB' := Hyp2F1Calc.not_nonposInt_of hB
  have ha0 := (H.inv_pos a ha).2
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨(H.split A ha p2).2.1, hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨hc, hm⟩⟩,
    .inl ha0, hF2.mono fun v hv => (H.binom_dom A ha hp hB' rfl hv).1⟩, ?_⟩
  have h := (H.binom A (w := fun v => v ^ 2) (y := fun v => P.pow (c * v) (m + 1)) (ρ := 2 * t⁻¹)
    ha hp hB' rfl p2 ((hasDerivAt_pow 2 t).congr_deriv (by push_cast; field_simp))
    ((K.hasDerivAt_scale (K.defined_add_one p1)).congr_deriv (by field_simp))).mul_const
      ((m + 1)⁻¹ * c⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rule39_nondegenerate_v2fractional_real : CRule.HoldsFX rule39_nondegenerate.heads rule39_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule39_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule39_nondegenerate.heads, rule39.heads]) hE)⟩

theorem rule39_nondegenerate_v2fractional_complex : CRule.HoldsFX rule39_nondegenerate.heads rule39_nondegenerate .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule39_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule39_nondegenerate.heads, rule39.heads]) hE)⟩

end

end OSR.Rubi.S1_1_2_2
