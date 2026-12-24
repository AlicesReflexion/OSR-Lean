module

public import OSR.Rubi.C1.S1_1_2_3.Stated3
public import OSR.Toolkit.Elliptic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^(±1/2) (c + d x²)^(-1/2) dx` for `c > 0` and `d/c < 0`.  With `y = √(-d/c) x`,
`c + d x² = c (1 - y²)`.  The results with `arcsin y` use `a + b x² = a (1 - m y²)`,
`m = b c/(a d)`, for `a > 0`; those with `arccos y` use `a + b x² = (a - b c/d) (1 - m (1 - y²))`,
`m = b c/(b c - a d)`, for `a - b c/d > 0`.

The results with `arccos` are not real at amplitudes beyond `π/2` for `m > 1`, which is `a < 0`, so
these rules are proved over ℝ only with a condition on `a` added.  Those proofs, and the one of the
rule with `EllipticF` over ℂ, are in `Proofs6`. -/

namespace OSR.Rubi.S1_1_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rule45_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdF : ReadsF I F DF) :
    AntiderivHoldsUnderF I P "x" rule45.conditions rule45.body rule45.result := by
  intro env hcs t hF
  simp [rule45, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨⟨-, hk1⟩, hq0⟩, hc, ha⟩ := hcs
  have hk0 : -(d * c⁻¹) ≠ 0 := fun h =>
    hq0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [R.sq _ hk1, h]))
  have hq2 := R.sq _ hk1
  have hd0 : d ≠ 0 := fun h => hk0 (by simp [h])
  generalize I.root (-(d * c⁻¹)) 2 = q at *
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hc2 := R.root_ne hc1 hc0
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne ha1 ha0
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hs : ∀ v, a + b * v ^ 2 = a * (1 - (b * c * (d⁻¹ * a⁻¹)) * (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  obtain ⟨⟨h2, h1⟩, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 :=
    h0.mono fun v hv => right_ne_zero_of_mul (K.ne_of_closed_neg_one (by simpa using hv))
  have n2 : ∀ᶠ v in 𝓝 t, I.root (a + b * v ^ 2) 2 ≠ 0 :=
    h0.mono fun v hv => left_ne_zero_of_mul (K.ne_of_closed_neg_one (by simpa using hv))
  obtain ⟨g1, g2, g3⟩ := C.arcsin_F R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hr hs h1 n1 h2 n2
  refine ⟨⟨⟨⟨⟨ha1, hc1⟩, Or.inl hc0, hk1⟩, Or.inl ⟨⟨ha2, hc2⟩, hq0⟩⟩,
    ⟨⟨⟨Or.inl hc0, hk1⟩, g1⟩, Or.inl ⟨ha0, hd0⟩⟩, g2⟩,
    (g3.const_mul (q⁻¹ * ((I.root c 2)⁻¹ * (I.root a 2)⁻¹))).congr_deriv ?_⟩
  have := n2.self_of_nhds
  have := n1.self_of_nhds
  generalize I.root a 2 = A at *
  field_simp

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨ellipticF_supported_real, fun E hE => rule45_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsF.real hE)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule45_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE)⟩

theorem rule51_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdE : ReadsE I E DE)
    [CompleteSpace 𝕜] :
    AntiderivHoldsUnderF I P "x" rule51.conditions rule51.body rule51.result := by
  intro env hcs t hF
  simp [rule51, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨⟨-, hk1⟩, hq0⟩, hc, ha⟩ := hcs
  have hk0 : -(d * c⁻¹) ≠ 0 := fun h =>
    hq0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [R.sq _ hk1, h]))
  have hq2 := R.sq _ hk1
  have hd0 : d ≠ 0 := fun h => hk0 (by simp [h])
  generalize I.root (-(d * c⁻¹)) 2 = q at *
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hc2 := R.root_ne hc1 hc0
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne ha1 ha0
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hs : ∀ v, a + b * v ^ 2 = a * (1 - (b * c * (d⁻¹ * a⁻¹)) * (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  obtain ⟨h2, h1, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one hv
  obtain ⟨g1, g2, g3⟩ := C.arcsin_E R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hr hs h1 n1 h2
  refine ⟨⟨⟨ha1, ⟨hc1, Or.inl hc0, hk1⟩, Or.inl ⟨hc2, hq0⟩⟩,
    ⟨⟨⟨Or.inl hc0, hk1⟩, g1⟩, Or.inl ⟨ha0, hd0⟩⟩, g2⟩,
    (g3.const_mul (I.root a 2 * (q⁻¹ * (I.root c 2)⁻¹))).congr_deriv ?_⟩
  have := n1.self_of_nhds
  generalize I.root a 2 = A at *
  field_simp

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨ellipticE_supported_real, fun E hE => rule51_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsE.real hE)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule51_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsE.complex hE)⟩

theorem rule52_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdE : ReadsE I E DE)
    {cs : List Cond} (hsub : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ c ∈ rule52.conditions, CondF I P env c)
    (hm : ∀ env, (∀ c ∈ cs, CondF I P env c) → FullE I DE (env "b" * env "c" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹)) :
    AntiderivHoldsUnderF I P "x" cs rule52.body rule52.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rule52, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨-, hdc⟩, hc, ⟨-, ha⟩⟩ := hcs
  have hk := R.neg_pos _ hdc
  obtain ⟨hk1, hk0⟩ := R.pos _ hk
  have hq0 := R.root_ne hk1 hk0
  have hq2 := R.sq _ hk1
  have hd0 : d ≠ 0 := fun h => hk0 (by simp [h])
  generalize I.root (-(d * c⁻¹)) 2 = q at *
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hc2 := R.root_ne hc1 hc0
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne ha1 ha0
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hm0 : b * c + -(a * d) ≠ 0 := fun h => ha0 (by
    field_simp
    linear_combination -h)
  have hs : ∀ v, a + b * v ^ 2 = (a + -(b * c * d⁻¹)) * (1 - (b * c * (b * c + -(a * d))⁻¹) * (1 - (q * v) ^ 2)) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  obtain ⟨h2, h1, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 := h0.mono fun v hv => K.ne_of_closed_neg_one hv
  obtain ⟨g1, g2, g3⟩ := C.arccos_E R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hq0 hm hr hs h1 n1 h2
  refine ⟨⟨⟨⟨Or.inl hd0, ha1⟩, ⟨hc1, Or.inl hc0, hk1⟩, Or.inl ⟨hc2, hq0⟩⟩,
    ⟨⟨⟨Or.inl hc0, hk1⟩, g1⟩, Or.inl hm0⟩, g2⟩,
    (g3.const_mul (I.root (a + -(b * c * d⁻¹)) 2 * (q⁻¹ * (I.root c 2)⁻¹))).fun_neg.congr_deriv ?_⟩
  have := n1.self_of_nhds
  generalize I.root (a + -(b * c * d⁻¹)) 2 = A at *
  field_simp

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule52_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsE.complex hE)
    (fun _ h => h) (fun _ _ => fullE_complex _)⟩

end

end OSR.Rubi.S1_1_2_3
