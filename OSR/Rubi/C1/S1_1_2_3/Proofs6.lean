module

public import OSR.Rubi.C1.S1_1_2_3.Stated4
public import OSR.Rubi.C1.S1_1_2_3.Proofs5
public import OSR.Toolkit.Elliptic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^(±1/2) (c + d x²)^(-1/2) dx` for `c > 0` and `d/c < 0`.  With `y = √(-d/c) x`,
`c + d x² = c (1 - y²)`.  The results with `arcsin y` use `a + b x² = a (1 - m y²)`,
`m = b c/(a d)`, for `a > 0`; those with `arccos y` use `a + b x² = (a - b c/d) (1 - m (1 - y²))`,
`m = b c/(b c - a d)`, for `a - b c/d > 0`.

The results with `arccos` hold over ℝ only for `m ≤ 1` (`m < 1` for `EllipticF`), which is
`a ≥ 0` (`a > 0`): amplitudes beyond `π/2` occur, and there the result is not real for `m > 1`.
Over ℂ `EllipticF` needs `m ≠ 1`, which is `a ≠ 0`.  The rules with `arcsin`,
and #47 (`arccos` with `EllipticE`) over ℂ, are in `Proofs5`. -/

namespace OSR.Rubi.S1_1_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rule46_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdF : ReadsF I F DF)
    {cs : List Cond} (hsub : ∀ env, (∀ c ∈ cs, CondF I P env c) → ∀ c ∈ rule46.conditions.take 3, CondF I P env c)
    (hm : ∀ env, (∀ c ∈ cs, CondF I P env c) → FullF I DF (env "b" * env "c" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹)) :
    AntiderivHoldsUnderF I P "x" cs rule46.body rule46.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  replace hcs := hsub env hcs
  simp [rule46, List.take, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdF.val, rdF.dom,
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
  obtain ⟨⟨h2, h1⟩, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 :=
    h0.mono fun v hv => right_ne_zero_of_mul (K.ne_of_closed_neg_one (by simpa using hv))
  have n2 : ∀ᶠ v in 𝓝 t, I.root (a + b * v ^ 2) 2 ≠ 0 :=
    h0.mono fun v hv => left_ne_zero_of_mul (K.ne_of_closed_neg_one (by simpa using hv))
  obtain ⟨g1, g2, g3⟩ := C.arccos_F R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hm hr hs h1 n1 h2 n2
  refine ⟨⟨⟨⟨⟨hc1, Or.inl hc0, hk1⟩, Or.inl hd0, ha1⟩, Or.inl ⟨⟨hc2, hq0⟩, ha2⟩⟩,
    ⟨⟨⟨Or.inl hc0, hk1⟩, g1⟩, Or.inl hm0⟩, g2⟩,
    (g3.const_mul ((I.root (a + -(b * c * d⁻¹)) 2)⁻¹ * (q⁻¹ * (I.root c 2)⁻¹))).fun_neg.congr_deriv ?_⟩
  have := n2.self_of_nhds
  have := n1.self_of_nhds
  generalize I.root (a + -(b * c * d⁻¹)) 2 = A at *
  field_simp

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule46_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE)
    (fun _ h c hc => h c (List.mem_of_mem_take hc)) (fun env h => by
      have hp := (EllipticRoot.complex E).pos
      simp [rule46, CondF, evalF, DefinedF, (PowerCalc.complexWith E).pow_neg_one] at h
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
      obtain ⟨⟨-, hdc⟩, -, ⟨-, hA⟩, ha⟩ := h
      have hd0 : d ≠ 0 := fun h =>
        (hp _ ((EllipticRoot.complex E).neg_pos _ hdc)).2 (by simp [h])
      have hA0 := (hp _ hA).2
      have hm0 : b * c + -(a * d) ≠ 0 := fun h => hA0 (by
        field_simp
        linear_combination -h)
      refine fullF_complex fun h1 => mul_ne_zero ha hd0 ?_
      rw [mul_inv_eq_one₀ hm0] at h1
      linear_combination h1)⟩

theorem rule46_nondegenerate_v2fractional_real : CRule.HoldsFX rule46_nondegenerate.heads rule46_nondegenerate .real :=
  ⟨ellipticF_supported_real, fun E hE => rule46_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsF.real hE)
    (cs := rule46_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule46_nondegenerate, rule46, List.take] :
      ∀ c ∈ rule46.conditions.take 3, c ∈ rule46_nondegenerate.conditions) c hc))
    (fun env h => by
      simp [rule46_nondegenerate, CondF, evalF, DefinedF, (PowerCalc.realWith E).pow_neg_one, Interp.withExt,
        Interp.real] at h
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
      obtain ⟨⟨-, hdc⟩, hc, ⟨-, hA⟩, ha⟩ := h
      have hd : d < 0 := by
        have := mul_neg_of_neg_of_pos hdc hc
        rwa [inv_mul_cancel_right₀ hc.ne'] at this
      have h1 : 0 < b * c + -(a * d) := by
        have := mul_neg_of_pos_of_neg (sub_pos.2 hA) hd
        have h2 : (a - b * c * d⁻¹) * d = a * d - b * c := by have := hd.ne; field_simp
        linarith
      have := ha
      refine fullF_real ?_
      rw [← div_eq_mul_inv, div_lt_one h1]
      linarith [mul_neg_of_pos_of_neg ha hd])⟩

theorem rule46_nondegenerate_v2fractional_complex : CRule.HoldsFX rule46_nondegenerate.heads rule46_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule46_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE)
    (cs := rule46_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule46_nondegenerate, rule46, List.take] :
      ∀ c ∈ rule46.conditions.take 3, c ∈ rule46_nondegenerate.conditions) c hc))
    (fun env h => by
      have hp := (EllipticRoot.complex E).pos
      simp [rule46_nondegenerate, CondF, evalF, DefinedF, (PowerCalc.complexWith E).pow_neg_one] at h
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
      obtain ⟨⟨-, hdc⟩, -, ⟨-, hA⟩, hap⟩ := h
      have ha := (hp _ hap).2
      have hd0 : d ≠ 0 := fun h =>
        (hp _ ((EllipticRoot.complex E).neg_pos _ hdc)).2 (by simp [h])
      have hA0 := (hp _ hA).2
      have hm0 : b * c + -(a * d) ≠ 0 := fun h => hA0 (by
        field_simp
        linear_combination -h)
      refine fullF_complex fun h1 => mul_ne_zero ha hd0 ?_
      rw [mul_inv_eq_one₀ hm0] at h1
      linear_combination h1)⟩

theorem rule52_nondegenerate_v2fractional_real : CRule.HoldsFX rule52_nondegenerate.heads rule52_nondegenerate .real :=
  ⟨ellipticE_supported_real, fun E hE => rule52_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsE.real hE)
    (cs := rule52_nondegenerate.conditions) (fun _ h c hc => h c ((by simp [rule52_nondegenerate, rule52] :
      ∀ c ∈ rule52.conditions, c ∈ rule52_nondegenerate.conditions) c hc))
    (fun env h => by
      simp [rule52_nondegenerate, CondF, evalF, DefinedF, (PowerCalc.realWith E).pow_neg_one, Interp.withExt,
        Interp.real] at h
      generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
      obtain ⟨⟨-, hdc⟩, hc, ⟨-, hA⟩, ha⟩ := h
      have hd : d < 0 := by
        have := mul_neg_of_neg_of_pos hdc hc
        rwa [inv_mul_cancel_right₀ hc.ne'] at this
      have h1 : 0 < b * c + -(a * d) := by
        have := mul_neg_of_pos_of_neg (sub_pos.2 hA) hd
        have h2 : (a - b * c * d⁻¹) * d = a * d - b * c := by have := hd.ne; field_simp
        linarith
      replace ha : 0 ≤ a := ha.elim le_of_lt fun h => h.ge
      refine fullE_real ?_
      rw [← div_eq_mul_inv, div_le_one h1]
      linarith [mul_nonpos_of_nonneg_of_nonpos ha hd.le])⟩

theorem rule52_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule52_nondegenerate.heads rule52_nondegenerate .complex :=
  ⟨rule52_v2fractional_complex.1, fun E hE env h => rule52_v2fractional_complex.2 E hE env fun c hc =>
    h c ((by simp [rule52_nondegenerate, rule52] :
      ∀ c ∈ rule52.conditions, c ∈ rule52_nondegenerate.conditions) c hc)⟩

end

end OSR.Rubi.S1_1_2_3
