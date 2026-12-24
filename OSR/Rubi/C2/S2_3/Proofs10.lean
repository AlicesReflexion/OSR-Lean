module

public import OSR.Rubi.C2.S2_3.Stated6
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ G^(h (f + g x)) (a + b F^(e (c + d x)))^p dx` for `a > 0`, with
`₂F₁(-p, B; B + 1; -b F^(e (c + d x))/a)` and `B = g h log G/(d e log F)`. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule58_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule58_nondegenerate.conditions rule58_nondegenerate.body rule58_nondegenerate.result := by
  intro env hcs t hF
  simp [rule58_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = Fb, env "e" = e, env "c" = c, env "d" = d, env "p" = p at *
  have hp : ∀ k : ℤ, p ≠ k := by tauto
  have ha : I.lt 0 a := by
    rcases hcs.1 with ⟨k, hk⟩ | h
    · exact absurd hk (hp k)
    · exact h
  have hB : ∀ k : ℤ, g * h * I.ln G * ((I.ln Fb)⁻¹ * (e⁻¹ * d⁻¹)) ≠ k := by tauto
  have lG : I.lnDefined G := by tauto
  have lF : I.lnDefined Fb := by tauto
  have hB0 : g * h * I.ln G * ((I.ln Fb)⁻¹ * (e⁻¹ * d⁻¹)) ≠ 0 := by simpa using hB 0
  have hg : g ≠ 0 := by tauto
  have hh : h ≠ 0 := by tauto
  have he : e ≠ 0 := by tauto
  have hd : d ≠ 0 := by tauto
  have nG : I.ln G ≠ 0 := fun h => hB0 (by rw [h]; simp)
  have nF : I.ln Fb ≠ 0 := fun h => hB0 (by rw [h]; simp)
  have hB' := Hyp2F1Calc.not_nonposInt_of hB
  have ha0 := (H.inv_pos a ha).2
  simp only [mul_right_comm b a⁻¹]
  obtain ⟨hF1, hF3, hF2⟩ := hF
  have p2 := hF2.self_of_nhds
  refine ⟨⟨⟨⟨(H.split A ha p2).2.1, hF1⟩, lG, .inl ⟨⟨hg, hh⟩, nG⟩⟩,
    ⟨⟨lG, lF, .inl ⟨⟨hd, he⟩, nF⟩⟩, .inl ha0, hF3⟩,
    hF2.mono fun v hv => (H.binom_dom A ha hp hB' rfl hv).1⟩, ?_⟩
  have ex : ∀ (X q r s : 𝕜), I.lnDefined X → HasDerivAt (fun v => P.pow X (q * (r + s * v)))
      (P.pow X (q * (r + s * t)) * I.ln X * (q * s)) t := fun X q r s hX =>
    (A.const_base X _ hX).comp t (by
      simpa using (((hasDerivAt_id' t).const_mul s).const_add r).const_mul q)
  have h := (H.binom A (w := fun v => P.pow Fb (e * (c + d * v)))
    (y := fun v => P.pow G (h * (f + g * v))) (ρ := I.ln Fb * (e * d)) ha hp hB' rfl p2
    ((ex Fb e c d lF).congr_deriv (by ring))
    ((ex G h f g lG).congr_deriv (by field_simp))).mul_const ((I.ln G)⁻¹ * (h⁻¹ * g⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rule58_nondegenerate_v2fractional_real : CRule.HoldsFX rule58_nondegenerate.heads rule58_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule58_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule58_nondegenerate.heads, rule58.heads]) hE)⟩

theorem rule58_nondegenerate_v2fractional_complex : CRule.HoldsFX rule58_nondegenerate.heads rule58_nondegenerate .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule58_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule58_nondegenerate.heads, rule58.heads]) hE)⟩

end

end OSR.Rubi.S2_3
