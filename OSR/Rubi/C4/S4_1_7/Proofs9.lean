module

public import OSR.Rubi.C4.S4_1_7.Stated6
public import OSR.Toolkit.Elliptic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b sin²(e + f x))^(±1/2) dx` for `a > 0`, with the parameter `m = -b/a`:
`a + b sin² φ = a (1 - m sin² φ)`.  Over ℂ the results are defined wherever the integrands are,
when `f ≠ 0`, and `a + b ≠ 0` for `EllipticF`.  Over ℝ this also needs `m ≤ 1` (`m < 1` for
`EllipticF`): for `m > 1` the results are real only on the interval around amplitude `0`. -/

namespace OSR.Rubi.S4_1_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rule9_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdE : ReadsE I E DE)
    {cs : List Cond} (hsub : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ c ∈ rule9.conditions, CondF I P env c)
    (hm : ∀ env, (∀ c ∈ cs, CondF I P env c) → FullE I DE (-(env "b" * (env "a")⁻¹))) :
    AntiderivHoldsUnderF I P "x" cs rule9.body rule9.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rule9, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨ha, -, hf⟩ := hcs
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne ha1 ha0
  obtain ⟨h3, h4⟩ := C.affine_E R (e := e) (f := f) (t := t) (g := fun v => e + f * v)
    (r := fun v => a + b * I.sin (e + f * v) ^ 2) hf ha hm (fun v => rfl)
    (fun v => by field_simp; ring) hF
  refine ⟨⟨⟨ha1, Or.inl hf⟩, Or.inl ha0, h3⟩,
    (h4.const_mul (I.root a 2 * f⁻¹)).congr_deriv ?_⟩
  field_simp

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule9_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsE.complex hE)
    (fun _ h => h) (fun _ _ => fullE_complex _)⟩

theorem rule9_nondegenerate_v2fractional_real : CRule.HoldsFX rule9_nondegenerate.heads rule9_nondegenerate .real :=
  ⟨ellipticE_supported_real, fun E hE => rule9_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsE.real hE)
    (cs := rule9_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule9_nondegenerate, rule9] :
      ∀ c ∈ rule9.conditions, c ∈ rule9_nondegenerate.conditions) c hc))
    (fun env h => by
      simp [rule9_nondegenerate, CondF, evalF, DefinedF, Interp.withExt, Interp.real] at h
      refine fullE_real ?_
      rw [← neg_mul, ← div_eq_mul_inv, div_le_one h.1]
      rcases h.2.2.2 with h | h <;> linarith)⟩

theorem rule9_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule9_nondegenerate.heads rule9_nondegenerate .complex :=
  ⟨rule9_v2fractional_complex.1, fun E hE env h => rule9_v2fractional_complex.2 E hE env fun c hc =>
    h c ((by simp [rule9_nondegenerate, rule9] :
      ∀ c ∈ rule9.conditions, c ∈ rule9_nondegenerate.conditions) c hc)⟩

theorem rule14_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdF : ReadsF I F DF)
    {cs : List Cond} (hsub : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ c ∈ rule14.conditions, CondF I P env c)
    (hm : ∀ env, (∀ c ∈ cs, CondF I P env c) → FullF I DF (-(env "b" * (env "a")⁻¹))) :
    AntiderivHoldsUnderF I P "x" cs rule14.body rule14.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨ha, -, hf, -⟩ := hcs
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne ha1 ha0
  obtain ⟨hF, hF0⟩ := hF
  replace hF0 : ∀ᶠ v in 𝓝 t, I.root (a + b * I.sin (e + f * v) ^ 2) 2 ≠ 0 :=
    hF0.mono fun v hv => K.ne_of_closed_neg_one hv
  obtain ⟨h3, h4⟩ := C.affine_F R (e := e) (f := f) (t := t) (g := fun v => e + f * v)
    (r := fun v => a + b * I.sin (e + f * v) ^ 2) ha hm (fun v => rfl)
    (fun v => by field_simp; ring) hF hF0
  refine ⟨⟨⟨ha1, Or.inl ⟨ha2, hf⟩⟩, Or.inl ha0, h3⟩,
    (h4.const_mul (f⁻¹ * (I.root a 2)⁻¹)).congr_deriv ?_⟩
  have := hF0.self_of_nhds
  field_simp

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule14_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE)
    (fun _ h => h) (fun env h => by
      simp [rule14, CondF, evalF, DefinedF] at h
      refine fullF_complex fun h1 => h.2.2.2 ?_
      have h0 : env "a" ≠ 0 := ((EllipticRoot.complex E).pos _ h.1).2
      field_simp at h1
      linear_combination -h1)⟩

theorem rule14_nondegenerate_v2fractional_real : CRule.HoldsFX rule14_nondegenerate.heads rule14_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => rule14_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsF.real hE)
    (cs := rule14_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule14_nondegenerate, rule14] :
      ∀ c ∈ rule14.conditions, c ∈ rule14_nondegenerate.conditions) c hc))
    (fun env h => by
      simp [rule14_nondegenerate, CondF, evalF, DefinedF, Interp.withExt, Interp.real] at h
      refine fullF_real ?_
      rw [← neg_mul, ← div_eq_mul_inv, div_lt_one h.1]
      linarith [h.2.2.2.2])⟩

theorem rule14_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule14_nondegenerate.heads rule14_nondegenerate .complex :=
  ⟨rule14_v2fractional_complex.1, fun E hE env h => rule14_v2fractional_complex.2 E hE env fun c hc =>
    h c ((by simp [rule14_nondegenerate, rule14] :
      ∀ c ∈ rule14.conditions, c ∈ rule14_nondegenerate.conditions) c hc)⟩

end

end OSR.Rubi.S4_1_7
