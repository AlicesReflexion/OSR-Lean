module

public import OSR.Rubi.C1.S1_1_2_4.Stated3
public import OSR.Toolkit.AppellF1Calc
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md)

`∫ (e x)^m (a + b x²)^p (c + d x²)^q dx` with `F₁((m+1)/2; -p, -q; (m+3)/2; -b x²/a, -d x²/c)`. -/

namespace OSR.Rubi.S1_1_2_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule66_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule66_nondegenerate.conditions rule66_nondegenerate.body rule66_nondegenerate.result := by
  intro env hcs t hF
  simp [rule66_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨-, -, -, ha, hc, e0, -, a0, -, -, c0, -, -, hp', hq', hB'⟩ := hcs
  have hp := H.exponent (l := a) (p := p) ha hp'
  have hq := H.exponent (l := c) (p := q) hc hq'
  have hB : ¬NonposInt ((m + 1) * 2⁻¹) :=
    hB'.elim (fun h => Hyp2F1Calc.not_nonposInt_of h) fun h => H.pos _ h
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨⟨(AppellF1Calc.factor K H A a0 hp p2).2.1, (AppellF1Calc.factor K H A c0 hq p4).2.1⟩, hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨e0, hm⟩⟩,
    ⟨.inl a0, .inl c0⟩, (hF2.and hF4).mono fun v hv =>
      ⟨by ring, hB, (AppellF1Calc.factor K H A a0 hp hv.1).1, (AppellF1Calc.factor K H A c0 hq hv.2).1⟩⟩, ?_⟩
  have h := (AppellF1Calc.binom K H A (w := fun v => v ^ 2) (y := fun v => P.pow (e * v) (m + 1))
    (σ := 2 * t⁻¹ * P.pow (e * t) (m + 1)) a0 c0 hp hq hB p2 p4
    ((K.hasDerivAt_scale (K.defined_add_one p1)).congr_deriv (by field_simp)) (hasDerivAt_pow 2 t)
    (by push_cast; field_simp)).mul_const ((m + 1)⁻¹ * e⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rule66_nondegenerate_v2fractional_real : CRule.HoldsFX rule66_nondegenerate.heads rule66_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => rule66_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [rule66_nondegenerate.heads, rule66.heads]) hE)⟩

theorem rule66_nondegenerate_v2fractional_complex : CRule.HoldsFX rule66_nondegenerate.heads rule66_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => rule66_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [rule66_nondegenerate.heads, rule66.heads]) hE)⟩

end

end OSR.Rubi.S1_1_2_4
