module

public import OSR.Rubi.C4.S4_1_1_1.Stated5
public import OSR.Toolkit.Elliptic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md)

The rules with `EllipticE` and `EllipticF`.  With `u = c + d x`,
`a + b sin u = (a + b) (1 - m sin² ((u - π/2)/2))` for `m = 2 b/(a + b)`, and
`a + b sin u = (a - b) (1 - m sin² ((u + π/2)/2))` for `m = -2 b/(a - b)`.  The proofs are
instances of `EllipticCalc.affine_E` and `affine_F`.

Over ℂ the results are defined wherever the integrands are, when `d ≠ 0`.  Over ℝ this also needs
`m < 1`: for `m > 1` the integrand is real on one interval in each period, and RUBI's result is
real only on the one around amplitude `0`.  On the others it differs from a real antiderivative
by a complex constant.  `m = 2` in #7 and #8, which are therefore proved over ℂ only. -/

namespace OSR.Rubi.S4_1_1_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rule8_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdE : ReadsE I E DE)
    (hm : FullE I DE 2) :
    AntiderivHoldsUnderF I P "x" rule8.conditions rule8.body rule8.result := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdE.val, rdE.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d at *
  have hd := hcs
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨h3, h4⟩ := C.affine_E R (e := 2⁻¹ * (c + -(I.pi * 2⁻¹))) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v)) (r := fun v => I.sin (c + d * v))
    (mul_ne_zero (inv_ne_zero h2) hd) R.one_pos hm (fun v => by ring) (fun v => by
    have := C.sin_sub (c + d * v)
    rw [show 2⁻¹ * (c + d * v - I.pi * 2⁻¹) = 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v) by ring] at this
    rw [this, one_mul]) hF
  refine ⟨⟨Or.inl hd, Or.inl h2, h3⟩, (h4.const_mul (2 * d⁻¹)).congr_deriv ?_⟩
  rw [R.root_one]
  field_simp

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule8_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsE.complex hE)
    (fullE_complex 2)⟩

theorem rule9_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdF : ReadsF I F DF)
    (hm : FullF I DF 2) :
    AntiderivHoldsUnderF I P "x" rule9.conditions rule9.body rule9.result := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdF.val, rdF.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d at *
  have hd := hcs
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨hF, hF0⟩ := hF
  have hF0 : ∀ᶠ v in 𝓝 t, I.root (I.sin (c + d * v)) 2 ≠ 0 := hF0.mono fun v hv => K.ne_of_closed_neg_one hv
  obtain ⟨h3, h4⟩ := C.affine_F R (e := 2⁻¹ * (c + -(I.pi * 2⁻¹))) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v)) (r := fun v => I.sin (c + d * v))
    R.one_pos hm (fun v => by ring) (fun v => by
    have := C.sin_sub (c + d * v)
    rw [show 2⁻¹ * (c + d * v - I.pi * 2⁻¹) = 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v) by ring] at this
    rw [this, one_mul]) hF hF0
  refine ⟨⟨Or.inl hd, Or.inl h2, h3⟩, (h4.const_mul (2 * d⁻¹)).congr_deriv ?_⟩
  rw [R.root_one]
  have := hF0.self_of_nhds
  field_simp

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule9_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE)
    (fullF_complex (by norm_num))⟩

theorem rule23_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdE : ReadsE I E DE)
    {cs : List Cond} (hsub : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ c ∈ rule23.conditions, CondF I P env c)
    (hm : ∀ env, (∀ c ∈ cs, CondF I P env c) → FullE I DE (2 * env "b" * (env "a" + env "b")⁻¹)) :
    AntiderivHoldsUnderF I P "x" cs rule23.body rule23.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, hD, -, -, hd⟩ := hcs
  obtain ⟨hD1, hD0⟩ := R.pos _ hD
  have hD2 := R.root_ne hD1 hD0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨h3, h4⟩ := C.affine_E R (e := 2⁻¹ * (c + -(I.pi * 2⁻¹))) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v)) (r := fun v => a + b * I.sin (c + d * v))
    (mul_ne_zero (inv_ne_zero h2) hd) hD hm (fun v => by ring) (fun v => by
    have := C.sin_sub (c + d * v)
    rw [show 2⁻¹ * (c + d * v - I.pi * 2⁻¹) = 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v) by ring] at this
    rw [this]
    field_simp
    ring) hF
  refine ⟨⟨⟨hD1, Or.inl hd⟩, ⟨Or.inl h2, Or.inl hD0⟩, h3⟩,
    (h4.const_mul (2 * I.root (a + b) 2 * d⁻¹)).congr_deriv ?_⟩
  field_simp

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule23_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsE.complex hE)
    (fun _ h => h) (fun _ _ => fullE_complex _)⟩

theorem rule23_nondegenerate_v2fractional_real : CRule.HoldsFX rule23_nondegenerate.heads rule23_nondegenerate .real :=
  ⟨ellipticE_supported_real, fun E hE => rule23_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsE.real hE)
    (cs := rule23_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule23_nondegenerate, rule23] :
      ∀ c ∈ rule23.conditions, c ∈ rule23_nondegenerate.conditions) c hc))
    (fun env h => by
      simp [rule23_nondegenerate, CondF, evalF, DefinedF, Interp.withExt, Interp.real] at h
      refine fullE_real ?_
      rw [← div_eq_mul_inv, div_le_one (by linarith [h.2.1])]
      linarith [h.2.2.2.2.2])⟩

theorem rule23_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule23_nondegenerate.heads rule23_nondegenerate .complex :=
  ⟨rule23_v2fractional_complex.1, fun E hE env h => rule23_v2fractional_complex.2 E hE env fun c hc =>
    h c ((by simp [rule23_nondegenerate, rule23] :
      ∀ c ∈ rule23.conditions, c ∈ rule23_nondegenerate.conditions) c hc)⟩

theorem rule24_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdE : ReadsE I E DE)
    {cs : List Cond} (hsub : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ c ∈ rule24.conditions, CondF I P env c)
    (hm : ∀ env, (∀ c ∈ cs, CondF I P env c) → FullE I DE (-(2 * env "b" * (env "a" + -env "b")⁻¹))) :
    AntiderivHoldsUnderF I P "x" cs rule24.body rule24.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, hD, -, -, hd⟩ := hcs
  obtain ⟨hD1, hD0⟩ := R.pos _ hD
  have hD2 := R.root_ne hD1 hD0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨h3, h4⟩ := C.affine_E R (e := 2⁻¹ * (c + I.pi * 2⁻¹)) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + I.pi * 2⁻¹ + d * v)) (r := fun v => a + b * I.sin (c + d * v))
    (mul_ne_zero (inv_ne_zero h2) hd) hD hm (fun v => by ring) (fun v => by
    have := C.sin_add (c + d * v)
    rw [show 2⁻¹ * (c + d * v + I.pi * 2⁻¹) = 2⁻¹ * (c + I.pi * 2⁻¹ + d * v) by ring] at this
    rw [this]
    field_simp
    ring) hF
  refine ⟨⟨⟨hD1, Or.inl hd⟩, ⟨Or.inl h2, Or.inl hD0⟩, h3⟩,
    (h4.const_mul (2 * I.root (a + -b) 2 * d⁻¹)).congr_deriv ?_⟩
  field_simp

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule24_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsE.complex hE)
    (fun _ h => h) (fun _ _ => fullE_complex _)⟩

theorem rule24_nondegenerate_v2fractional_real : CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .real :=
  ⟨ellipticE_supported_real, fun E hE => rule24_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsE.real hE)
    (cs := rule24_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule24_nondegenerate, rule24] :
      ∀ c ∈ rule24.conditions, c ∈ rule24_nondegenerate.conditions) c hc))
    (fun env h => by
      simp [rule24_nondegenerate, CondF, evalF, DefinedF, Interp.withExt, Interp.real] at h
      refine fullE_real ?_
      rw [← neg_mul]
      rw [← div_eq_mul_inv, div_le_one (by linarith [h.2.1])]
      linarith [h.2.2.2.2.2])⟩

theorem rule24_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .complex :=
  ⟨rule24_v2fractional_complex.1, fun E hE env h => rule24_v2fractional_complex.2 E hE env fun c hc =>
    h c ((by simp [rule24_nondegenerate, rule24] :
      ∀ c ∈ rule24.conditions, c ∈ rule24_nondegenerate.conditions) c hc)⟩

theorem rule31_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdF : ReadsF I F DF)
    {cs : List Cond} (hsub : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ c ∈ rule31.conditions, CondF I P env c)
    (hm : ∀ env, (∀ c ∈ cs, CondF I P env c) → FullF I DF (2 * env "b" * (env "a" + env "b")⁻¹)) :
    AntiderivHoldsUnderF I P "x" cs rule31.body rule31.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, hD, -, -, hd⟩ := hcs
  obtain ⟨hD1, hD0⟩ := R.pos _ hD
  have hD2 := R.root_ne hD1 hD0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨hF, hF0⟩ := hF
  have hF0 : ∀ᶠ v in 𝓝 t, I.root (a + b * I.sin (c + d * v)) 2 ≠ 0 := hF0.mono fun v hv => K.ne_of_closed_neg_one hv
  obtain ⟨h3, h4⟩ := C.affine_F R (e := 2⁻¹ * (c + -(I.pi * 2⁻¹))) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v)) (r := fun v => a + b * I.sin (c + d * v))
    hD hm (fun v => by ring) (fun v => by
    have := C.sin_sub (c + d * v)
    rw [show 2⁻¹ * (c + d * v - I.pi * 2⁻¹) = 2⁻¹ * (c + -(I.pi * 2⁻¹) + d * v) by ring] at this
    rw [this]
    field_simp
    ring) hF hF0
  refine ⟨⟨⟨hD1, Or.inl ⟨hd, hD2⟩⟩, ⟨Or.inl h2, Or.inl hD0⟩, h3⟩,
    (h4.const_mul (2 * ((I.root (a + b) 2)⁻¹ * d⁻¹))).congr_deriv ?_⟩
  have := hF0.self_of_nhds
  field_simp

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule31_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE)
    (fun _ h => h) (fun env h => by
      simp [rule31, CondF, evalF, DefinedF, (PowerCalc.complexWith E).pow_two] at h
      refine fullF_complex fun h1 => h.1 ?_
      have h0 : env "a" + env "b" ≠ 0 := ((EllipticRoot.complex E).pos _ h.2.1).2
      field_simp at h1
      linear_combination (-(env "a" + env "b")) * h1)⟩

theorem rule31_nondegenerate_v2fractional_real : CRule.HoldsFX rule31_nondegenerate.heads rule31_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => rule31_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsF.real hE)
    (cs := rule31_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule31_nondegenerate, rule31] :
      ∀ c ∈ rule31.conditions, c ∈ rule31_nondegenerate.conditions) c hc))
    (fun env h => by
      simp [rule31_nondegenerate, CondF, evalF, DefinedF, Interp.withExt, Interp.real] at h
      refine fullF_real ?_
      rw [← div_eq_mul_inv, div_lt_one (by linarith [h.2.1])]
      linarith [h.2.2.2.2.2])⟩

theorem rule31_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule31_nondegenerate.heads rule31_nondegenerate .complex :=
  ⟨rule31_v2fractional_complex.1, fun E hE env h => rule31_v2fractional_complex.2 E hE env fun c hc =>
    h c ((by simp [rule31_nondegenerate, rule31] :
      ∀ c ∈ rule31.conditions, c ∈ rule31_nondegenerate.conditions) c hc)⟩

theorem rule32_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdF : ReadsF I F DF)
    {cs : List Cond} (hsub : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ c ∈ rule32.conditions, CondF I P env c)
    (hm : ∀ env, (∀ c ∈ cs, CondF I P env c) → FullF I DF (-(2 * env "b" * (env "a" + -env "b")⁻¹))) :
    AntiderivHoldsUnderF I P "x" cs rule32.body rule32.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rule32, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, hD, -, -, hd⟩ := hcs
  obtain ⟨hD1, hD0⟩ := R.pos _ hD
  have hD2 := R.root_ne hD1 hD0
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  obtain ⟨hF, hF0⟩ := hF
  have hF0 : ∀ᶠ v in 𝓝 t, I.root (a + b * I.sin (c + d * v)) 2 ≠ 0 := hF0.mono fun v hv => K.ne_of_closed_neg_one hv
  obtain ⟨h3, h4⟩ := C.affine_F R (e := 2⁻¹ * (c + I.pi * 2⁻¹)) (f := 2⁻¹ * d) (t := t)
    (g := fun v => 2⁻¹ * (c + I.pi * 2⁻¹ + d * v)) (r := fun v => a + b * I.sin (c + d * v))
    hD hm (fun v => by ring) (fun v => by
    have := C.sin_add (c + d * v)
    rw [show 2⁻¹ * (c + d * v + I.pi * 2⁻¹) = 2⁻¹ * (c + I.pi * 2⁻¹ + d * v) by ring] at this
    rw [this]
    field_simp
    ring) hF hF0
  refine ⟨⟨⟨hD1, Or.inl ⟨hd, hD2⟩⟩, ⟨Or.inl h2, Or.inl hD0⟩, h3⟩,
    (h4.const_mul (2 * ((I.root (a + -b) 2)⁻¹ * d⁻¹))).congr_deriv ?_⟩
  have := hF0.self_of_nhds
  field_simp

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule32_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE)
    (fun _ h => h) (fun env h => by
      simp [rule32, CondF, evalF, DefinedF, (PowerCalc.complexWith E).pow_two] at h
      refine fullF_complex fun h1 => h.1 ?_
      have h0 : env "a" + -env "b" ≠ 0 := ((EllipticRoot.complex E).pos _ h.2.1).2
      field_simp at h1
      linear_combination (-(env "a" + -env "b")) * h1)⟩

theorem rule32_nondegenerate_v2fractional_real : CRule.HoldsFX rule32_nondegenerate.heads rule32_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => rule32_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsF.real hE)
    (cs := rule32_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule32_nondegenerate, rule32] :
      ∀ c ∈ rule32.conditions, c ∈ rule32_nondegenerate.conditions) c hc))
    (fun env h => by
      simp [rule32_nondegenerate, CondF, evalF, DefinedF, Interp.withExt, Interp.real] at h
      refine fullF_real ?_
      rw [← neg_mul]
      rw [← div_eq_mul_inv, div_lt_one (by linarith [h.2.1])]
      linarith [h.2.2.2.2.2])⟩

theorem rule32_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule32_nondegenerate.heads rule32_nondegenerate .complex :=
  ⟨rule32_v2fractional_complex.1, fun E hE env h => rule32_v2fractional_complex.2 E hE env fun c hc =>
    h c ((by simp [rule32_nondegenerate, rule32] :
      ∀ c ∈ rule32.conditions, c ∈ rule32_nondegenerate.conditions) c hc)⟩

end

end OSR.Rubi.S4_1_1_1
