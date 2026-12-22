module

public import OSR.Heads.CosIntegral
public import OSR.Heads.SinIntegral
public import OSR.Rubi.C5.S5_1_6.Stated5
public import OSR.Rubi.C8.S8_4.Lemmas
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: powers of `a + b θ` with `CosIntegral` and `SinIntegral`

`θ` is `arccos (±1 + d x²)` or `arcsin (c + d x²)` with `c² = 1`.  The integrals are those of
`OSR.Toolkit.HalfAngles`. -/

namespace OSR.Rubi.S5_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Ci Si : 𝕜 → 𝕜} {DC DS : Set 𝕜}

/-- RUBI 5.1.6 #15 with the added condition, in any interpretation with these laws. -/
theorem rule15_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (si : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccos y → 1 - y ^ 2 ≠ 0 →
      A * 2⁻¹ + I.fn .arccos y * 2⁻¹ ∈ DC) :
    rule15_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule15_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.arccos_one hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccos_roots (r₁ := -(d * v ^ 2)) (r₂ := 2 + d * v ^ 2)
      (r₃ := -(2 * d * v ^ 2) + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v (hh.mono fun _ h => (C.inv.arccos_iff _).1 h)
      (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.ci_pair (c := 1) si ci hDS hb0 (one_pow 2) (H.du (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_inv (g := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (scaled' (l := -(d⁻¹ * b⁻¹)) e1 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * ((I.root (-(d * v ^ 2)) 2)⁻¹ * (I.root 2 2)⁻¹) = -d⁻¹ * (I.sin (θ v * 2⁻¹) * v⁻¹) :=
      by
    rw [HalfArc.over_root C h5.2.1 h6]; field_simp
  linear_combination (b⁻¹ * (I.cos (a * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)) + I.sin (a *
      (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

/-- RUBI 5.1.6 #15 with the added condition, over ℝ. -/
theorem rule15_nondegenerate_v2fractional_real : CRule.HoldsFX rule15_nondegenerate.heads
    rule15_nondegenerate .real :=
  ⟨by simp [Supported, rule15_nondegenerate.heads, rule15.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule15_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_4.sinIntegralCalc_real (hE.single (by simp [rule15_nondegenerate.heads, rule15.heads])))
      (S8_4.cosIntegralCalc_real (hE.single (by simp [rule15_nondegenerate.heads, rule15.heads])))
      (fun _ => trivial)
      (arccos_arg_real E)⟩

/-- RUBI 5.1.6 #15 with the added condition, over ℂ. -/
theorem rule15_nondegenerate_v2fractional_complex : CRule.HoldsFX rule15_nondegenerate.heads
    rule15_nondegenerate .complex :=
  ⟨by simp [Supported, rule15_nondegenerate.heads, rule15.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule15_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_4.sinIntegralCalc_complex (hE.single (by simp [rule15_nondegenerate.heads,
          rule15.heads])))
      (S8_4.cosIntegralCalc_complex (hE.single (by simp [rule15_nondegenerate.heads,
          rule15.heads])))
      (fun _ => trivial)
      (arccos_arg_complex E)⟩

/-- RUBI 5.1.6 #16 with the added condition, in any interpretation with these laws. -/
theorem rule16_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (si : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccos y → 1 - y ^ 2 ≠ 0 →
      A * 2⁻¹ + I.fn .arccos y * 2⁻¹ ∈ DC) :
    rule16_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule16_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.arccos_neg_one hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccos_roots (r₁ := 2 - d * v ^ 2) (r₂ := d * v ^ 2)
      (r₃ := 2 * d * v ^ 2 + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v (hh.mono fun _ h => (C.inv.arccos_iff _).1 h)
      (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.ci_pair (c := 1) si ci hDS hb0 (one_pow 2) (H.du (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_inv (g := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (scaled' (l := -(d⁻¹ * b⁻¹)) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.cos (θ v * 2⁻¹) * v⁻¹) := by
    rw [HalfArc.over_root C h5.2.2.1 h6]; field_simp
  linear_combination -(b⁻¹ * (I.cos (a * (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.sin (a
      * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

/-- RUBI 5.1.6 #16 with the added condition, over ℝ. -/
theorem rule16_nondegenerate_v2fractional_real : CRule.HoldsFX rule16_nondegenerate.heads
    rule16_nondegenerate .real :=
  ⟨by simp [Supported, rule16_nondegenerate.heads, rule16.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule16_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_4.sinIntegralCalc_real (hE.single (by simp [rule16_nondegenerate.heads, rule16.heads])))
      (S8_4.cosIntegralCalc_real (hE.single (by simp [rule16_nondegenerate.heads, rule16.heads])))
      (fun _ => trivial)
      (arccos_arg_real E)⟩

/-- RUBI 5.1.6 #16 with the added condition, over ℂ. -/
theorem rule16_nondegenerate_v2fractional_complex : CRule.HoldsFX rule16_nondegenerate.heads
    rule16_nondegenerate .complex :=
  ⟨by simp [Supported, rule16_nondegenerate.heads, rule16.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule16_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_4.sinIntegralCalc_complex (hE.single (by simp [rule16_nondegenerate.heads,
          rule16.heads])))
      (S8_4.cosIntegralCalc_complex (hE.single (by simp [rule16_nondegenerate.heads,
          rule16.heads])))
      (fun _ => trivial)
      (arccos_arg_complex E)⟩

/-- RUBI 5.1.6 #24 with the added condition, in any interpretation with these laws. -/
theorem rule24_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (si : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccos y → 1 - y ^ 2 ≠ 0 →
      A * 2⁻¹ + I.fn .arccos y * 2⁻¹ ∈ DC) :
    rule24_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule24_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.arccos_one hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccos_roots (r₁ := -(d * v ^ 2)) (r₂ := 2 + d * v ^ 2)
      (r₃ := -(2 * d * v ^ 2) + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v (hh.mono fun _ h => (C.inv.arccos_iff _).1 h)
      (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.ci_pair (c := 1) si ci hDS hb0 (one_pow 2) (H.du (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_inv_sq (g := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) (h := d⁻¹ * b⁻¹) hu.self_of_nhds
    (scaled' (l := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) e2 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * ((I.root (-(d * v ^ 2)) 2)⁻¹ * (I.root 2 2)⁻¹) = -d⁻¹ * (I.sin (θ v * 2⁻¹) * v⁻¹) :=
      by
    rw [HalfArc.over_root C h5.2.1 h6]; field_simp
  linear_combination ((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2 +
    -(((b ^ 2)⁻¹ * 2⁻¹) * (I.cos (a * (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.sin (a *
        (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 +
    (I.sin (θ v * 2⁻¹) * I.cos (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) * C.fn.half

/-- RUBI 5.1.6 #24 with the added condition, over ℝ. -/
theorem rule24_nondegenerate_v2fractional_real : CRule.HoldsFX rule24_nondegenerate.heads
    rule24_nondegenerate .real :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule24_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_4.sinIntegralCalc_real (hE.single (by simp [rule24_nondegenerate.heads, rule24.heads])))
      (S8_4.cosIntegralCalc_real (hE.single (by simp [rule24_nondegenerate.heads, rule24.heads])))
      (fun _ => trivial)
      (arccos_arg_real E)⟩

/-- RUBI 5.1.6 #24 with the added condition, over ℂ. -/
theorem rule24_nondegenerate_v2fractional_complex : CRule.HoldsFX rule24_nondegenerate.heads
    rule24_nondegenerate .complex :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule24_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_4.sinIntegralCalc_complex (hE.single (by simp [rule24_nondegenerate.heads,
          rule24.heads])))
      (S8_4.cosIntegralCalc_complex (hE.single (by simp [rule24_nondegenerate.heads,
          rule24.heads])))
      (fun _ => trivial)
      (arccos_arg_complex E)⟩

/-- RUBI 5.1.6 #25 with the added condition, in any interpretation with these laws. -/
theorem rule25_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (si : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccos y → 1 - y ^ 2 ≠ 0 →
      A * 2⁻¹ + I.fn .arccos y * 2⁻¹ ∈ DC) :
    rule25_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule25_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.arccos_neg_one hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccos_roots (r₁ := 2 - d * v ^ 2) (r₂ := d * v ^ 2)
      (r₃ := 2 * d * v ^ 2 + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v (hh.mono fun _ h => (C.inv.arccos_iff _).1 h)
      (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.ci_pair (c := 1) si ci hDS hb0 (one_pow 2) (H.du (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_inv_sq (g := -(2⁻¹ * d⁻¹ * (b ^ 2)⁻¹)) (h := d⁻¹ * b⁻¹) hu.self_of_nhds
    (scaled' (l := -(2⁻¹ * d⁻¹ * (b ^ 2)⁻¹)) e1 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.cos (θ v * 2⁻¹) * v⁻¹) := by
    rw [HalfArc.over_root C h5.2.2.1 h6]; field_simp
  linear_combination ((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2 +
    -(((b ^ 2)⁻¹ * 2⁻¹) * (I.cos (a * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)) + I.sin (a *
        (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 +
    (I.sin (θ v * 2⁻¹) * I.cos (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) * C.fn.half

/-- RUBI 5.1.6 #25 with the added condition, over ℝ. -/
theorem rule25_nondegenerate_v2fractional_real : CRule.HoldsFX rule25_nondegenerate.heads
    rule25_nondegenerate .real :=
  ⟨by simp [Supported, rule25_nondegenerate.heads, rule25.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule25_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_4.sinIntegralCalc_real (hE.single (by simp [rule25_nondegenerate.heads, rule25.heads])))
      (S8_4.cosIntegralCalc_real (hE.single (by simp [rule25_nondegenerate.heads, rule25.heads])))
      (fun _ => trivial)
      (arccos_arg_real E)⟩

/-- RUBI 5.1.6 #25 with the added condition, over ℂ. -/
theorem rule25_nondegenerate_v2fractional_complex : CRule.HoldsFX rule25_nondegenerate.heads
    rule25_nondegenerate .complex :=
  ⟨by simp [Supported, rule25_nondegenerate.heads, rule25.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule25_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_4.sinIntegralCalc_complex (hE.single (by simp [rule25_nondegenerate.heads,
          rule25.heads])))
      (S8_4.cosIntegralCalc_complex (hE.single (by simp [rule25_nondegenerate.heads,
          rule25.heads])))
      (fun _ => trivial)
      (arccos_arg_complex E)⟩

/-- RUBI 5.1.6 #14 with the added condition, in any interpretation with these laws. -/
theorem rule14_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (si : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ c A y, c ^ 2 = 1 → (I.lt (I.pi * 2⁻¹) A ∨ A = I.pi * 2⁻¹) → I.fnDefined .arcsin y →
      1 - y ^ 2 ≠ 0 → A * 2⁻¹ + c * (I.fn .arcsin y * 2⁻¹) ∈ DC) :
    rule14_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule14_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  replace hb := hb.2
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.arcsin_unit hv.self_of_nhds hd hc ha
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v hh (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ _ hc hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0]
      | (filter_upwards [hv, H.p_near, hu, hD] with v h1 h2 h3 h4
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.ci_pair (c := c) si ci hDS hb0 hc (H.du (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.trig_combinations hc e1 e2
  have h := H.int_inv (g := d⁻¹ * (b⁻¹ * 2⁻¹)) hu.self_of_nhds
    (scaled' (l := d⁻¹ * (b⁻¹ * 2⁻¹)) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.flip] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, unit_inv hc hd]
  linear_combination -(b⁻¹ * 2⁻¹ * ((c * I.cos (a * (b⁻¹ * 2⁻¹)) - I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a
      + b * θ v) * (c * (b⁻¹ * 2⁻¹))) +
    (c * I.cos (a * (b⁻¹ * 2⁻¹)) + I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))))) * h7 +
    ((I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹ * d⁻¹ * b⁻¹ * 2⁻¹ * I.cos (a * (b⁻¹ *
        2⁻¹)) *
      (Ci ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))) + Si ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))))) * hc

/-- RUBI 5.1.6 #14 with the added condition, over ℝ. -/
theorem rule14_nondegenerate_v2fractional_real : CRule.HoldsFX rule14_nondegenerate.heads
    rule14_nondegenerate .real :=
  ⟨by simp [Supported, rule14_nondegenerate.heads, rule14.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule14_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_4.sinIntegralCalc_real (hE.single (by simp [rule14_nondegenerate.heads, rule14.heads])))
      (S8_4.cosIntegralCalc_real (hE.single (by simp [rule14_nondegenerate.heads, rule14.heads])))
      (fun _ => trivial)
      (arcsin_arg_real E)⟩

/-- RUBI 5.1.6 #14 with the added condition, over ℂ. -/
theorem rule14_nondegenerate_v2fractional_complex : CRule.HoldsFX rule14_nondegenerate.heads
    rule14_nondegenerate .complex :=
  ⟨by simp [Supported, rule14_nondegenerate.heads, rule14.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule14_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_4.sinIntegralCalc_complex (hE.single (by simp [rule14_nondegenerate.heads,
          rule14.heads])))
      (S8_4.cosIntegralCalc_complex (hE.single (by simp [rule14_nondegenerate.heads,
          rule14.heads])))
      (fun _ => trivial)
      (arcsin_arg_complex E)⟩

/-- RUBI 5.1.6 #23 with the added condition, in any interpretation with these laws. -/
theorem rule23_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (si : IntegralCalc I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralCalc I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ c A y, c ^ 2 = 1 → (I.lt (I.pi * 2⁻¹) A ∨ A = I.pi * 2⁻¹) → I.fnDefined .arcsin y →
      1 - y ^ 2 ≠ 0 → A * 2⁻¹ + c * (I.fn .arcsin y * 2⁻¹) ∈ DC) :
    rule23_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule23_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  have h04 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h02 h02
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  replace hb := hb.2
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.arcsin_unit hv.self_of_nhds hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arcsin_root (r := -(2 * c * d * v ^ 2) + -(d ^ 2 * v ^ 4)) hc h (by linear_combination hc)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.inv.arcsin_ne _ _ v hh (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ _ hc hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, h04]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.ci_pair (c := c) si ci hDS hb0 hc (H.du (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.trig_combinations hc e1 e2
  have h := H.int_inv_sq (g := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) (h := -(d⁻¹ * (b⁻¹ * 2⁻¹)))
      hu.self_of_nhds
    (scaled' (l := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) e1 (by
      rfl))
    (by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, unit_inv hc hd]
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2 - ((b ^ 2)⁻¹ * 4⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c *
        (b⁻¹ * 2⁻¹))))) * h7

/-- RUBI 5.1.6 #23 with the added condition, over ℝ. -/
theorem rule23_nondegenerate_v2fractional_real : CRule.HoldsFX rule23_nondegenerate.heads
    rule23_nondegenerate .real :=
  ⟨by simp [Supported, rule23_nondegenerate.heads, rule23.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule23_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_4.sinIntegralCalc_real (hE.single (by simp [rule23_nondegenerate.heads, rule23.heads])))
      (S8_4.cosIntegralCalc_real (hE.single (by simp [rule23_nondegenerate.heads, rule23.heads])))
      (fun _ => trivial)
      (arcsin_arg_real E)⟩

/-- RUBI 5.1.6 #23 with the added condition, over ℂ. -/
theorem rule23_nondegenerate_v2fractional_complex : CRule.HoldsFX rule23_nondegenerate.heads
    rule23_nondegenerate .complex :=
  ⟨by simp [Supported, rule23_nondegenerate.heads, rule23.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => rule23_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_4.sinIntegralCalc_complex (hE.single (by simp [rule23_nondegenerate.heads,
          rule23.heads])))
      (S8_4.cosIntegralCalc_complex (hE.single (by simp [rule23_nondegenerate.heads,
          rule23.heads])))
      (fun _ => trivial)
      (arcsin_arg_complex E)⟩

end OSR.Rubi.S5_1_6
