module

public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Rubi.C7.S7_2_6.Stated5
public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: powers of `a + b θ` with `CoshIntegral` and `SinhIntegral`

`θ` is `arccosh (±1 + d x²)`.  The integrals are those of `OSR.Toolkit.HalfAngles`. -/

namespace OSR.Rubi.S7_2_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Chi Shi : 𝕜 → 𝕜} {DC DS : Set 𝕜}

/-- RUBI 7.2.6 #8 with the added condition, in any interpretation with these laws. -/
theorem rule8_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (shi : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccosh y → -1 + y ≠ 0 →
      A * 2⁻¹ + I.fn .arccosh y * 2⁻¹ ∈ DC) :
    rule8_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule8_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, shi.head,
    shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.arccosh_one hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccosh_roots (r₁ := d * v ^ 2) (r₂ := 2 + d * v ^ 2) h (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.chi_pair shi chi hDS hb0 (H.du (a := a) (b := b)) rfl hu.self_of_nhds
    hD.self_of_nhds
  have h := H.int_inv (g := d⁻¹ * b⁻¹) hu.self_of_nhds
    (scaled' (l := d⁻¹ * b⁻¹) e1 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.fn .sinh (θ v * 2⁻¹) * v⁻¹)
      := by
    rw [HalfArc.over_root C h5.2.2.1 h6]; field_simp
  linear_combination (b⁻¹ * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.fn
      .sinh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

/-- RUBI 7.2.6 #8 with the added condition, over ℝ. -/
theorem rule8_nondegenerate_v2fractional_real : CRule.HoldsFX rule8_nondegenerate.heads
    rule8_nondegenerate .real :=
  ⟨by simp [Supported, rule8_nondegenerate.heads, rule8.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rule8_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_5.sinhIntegralCalc_real (hE.single (by simp [rule8_nondegenerate.heads, rule8.heads])))
      (S8_5.coshIntegralCalc_real (hE.single (by simp [rule8_nondegenerate.heads, rule8.heads])))
      (fun _ => trivial)
      (arccosh_arg_real E)⟩

/-- RUBI 7.2.6 #8 with the added condition, over ℂ. -/
theorem rule8_nondegenerate_v2fractional_complex : CRule.HoldsFX rule8_nondegenerate.heads
    rule8_nondegenerate .complex :=
  ⟨by simp [Supported, rule8_nondegenerate.heads, rule8.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rule8_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_5.sinhIntegralCalc_complex (hE.single (by simp [rule8_nondegenerate.heads, rule8.heads])))
      (S8_5.coshIntegralCalc_complex (hE.single (by simp [rule8_nondegenerate.heads, rule8.heads])))
      (fun _ => trivial)
      (arccosh_arg_complex E)⟩

/-- RUBI 7.2.6 #9 with the added condition, in any interpretation with these laws. -/
theorem rule9_nondegenerate_holdsF (K : PowerCalc I P) (C : HalfCalc I P)
    (shi : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccosh y → -1 + y ≠ 0 →
      A * 2⁻¹ + I.fn .arccosh y * 2⁻¹ ∈ DC) :
    AntiderivHoldsUnderF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
        rule9_nondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfArc.two_ne C
  simp [rule9_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, shi.head, shi.dom,
    chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨ha, hi⟩ := hF
  have H := C.arccosh_neg_one hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hv := H.v_ne
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccosh_roots (r₁ := -2 + d * v ^ 2) (r₂ := d * v ^ 2) h (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim
      id (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.chi_pair shi chi hDS hb0 (H.du (a := a) (b := b)) rfl hu.self_of_nhds
    hD.self_of_nhds
  have h := H.int_inv (g := d⁻¹ * b⁻¹) hu.self_of_nhds
    (scaled' (l := d⁻¹ * b⁻¹) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.fn .cosh (θ v * 2⁻¹) * v⁻¹)
      := by
    rw [HalfArc.over_root C h5.2.2.2.1 h6]; field_simp
  linear_combination (b⁻¹ * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.fn
      .sinh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

/-- RUBI 7.2.6 #9 with the added condition, over ℝ. -/
theorem rule9_nondegenerate_v2fractional_real : CRule.HoldsFX rule9_nondegenerate.heads
    rule9_nondegenerate .real :=
  ⟨by simp [Supported, rule9_nondegenerate.heads, rule9.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rule9_nondegenerate_holdsF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_5.sinhIntegralCalc_real (hE.single (by simp [rule9_nondegenerate.heads, rule9.heads])))
      (S8_5.coshIntegralCalc_real (hE.single (by simp [rule9_nondegenerate.heads, rule9.heads])))
      (fun _ => trivial)
      (arccosh_arg_real E)⟩

/-- RUBI 7.2.6 #9 with the added condition, over ℂ. -/
theorem rule9_nondegenerate_v2fractional_complex : CRule.HoldsFX rule9_nondegenerate.heads
    rule9_nondegenerate .complex :=
  ⟨by simp [Supported, rule9_nondegenerate.heads, rule9.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rule9_nondegenerate_holdsF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_5.sinhIntegralCalc_complex (hE.single (by simp [rule9_nondegenerate.heads, rule9.heads])))
      (S8_5.coshIntegralCalc_complex (hE.single (by simp [rule9_nondegenerate.heads, rule9.heads])))
      (fun _ => trivial)
      (arccosh_arg_complex E)⟩

/-- RUBI 7.2.6 #14 with the added condition, in any interpretation with these laws. -/
theorem rule14_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (shi : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccosh y → -1 + y ≠ 0 →
      A * 2⁻¹ + I.fn .arccosh y * 2⁻¹ ∈ DC) :
    rule14_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule14_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, shi.head,
    shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.arccosh_one hv.self_of_nhds hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccosh_roots (r₁ := d * v ^ 2) (r₂ := 2 + d * v ^ 2) h (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.chi_pair shi chi hDS hb0 (H.du (a := a) (b := b)) rfl hu.self_of_nhds
    hD.self_of_nhds
  have h := H.int_inv_sq (g := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) (h := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (scaled' (l := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) e2 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.fn .sinh (θ v * 2⁻¹) * v⁻¹)
      := by
    rw [HalfArc.over_root C h5.2.2.1 h6]; field_simp
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2.2 +
    (((b ^ 2)⁻¹ * 2⁻¹) * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.fn
        .sinh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 -
    (I.fn .sinh (θ v * 2⁻¹) * I.fn .cosh (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) *
        C.fn.half

/-- RUBI 7.2.6 #14 with the added condition, over ℝ. -/
theorem rule14_nondegenerate_v2fractional_real : CRule.HoldsFX rule14_nondegenerate.heads
    rule14_nondegenerate .real :=
  ⟨by simp [Supported, rule14_nondegenerate.heads, rule14.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rule14_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_5.sinhIntegralCalc_real (hE.single (by simp [rule14_nondegenerate.heads, rule14.heads])))
      (S8_5.coshIntegralCalc_real (hE.single (by simp [rule14_nondegenerate.heads, rule14.heads])))
      (fun _ => trivial)
      (arccosh_arg_real E)⟩

/-- RUBI 7.2.6 #14 with the added condition, over ℂ. -/
theorem rule14_nondegenerate_v2fractional_complex : CRule.HoldsFX rule14_nondegenerate.heads
    rule14_nondegenerate .complex :=
  ⟨by simp [Supported, rule14_nondegenerate.heads, rule14.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rule14_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_5.sinhIntegralCalc_complex (hE.single (by simp [rule14_nondegenerate.heads,
          rule14.heads])))
      (S8_5.coshIntegralCalc_complex (hE.single (by simp [rule14_nondegenerate.heads,
          rule14.heads])))
      (fun _ => trivial)
      (arccosh_arg_complex E)⟩

/-- RUBI 7.2.6 #15 with the added condition, in any interpretation with these laws. -/
theorem rule15_nondegenerate_holdsF (K : PowerCalc I P) (C : HalfCalc I P)
    (shi : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hDC : ∀ A y, (I.lt 0 A ∨ A = 0) → I.fnDefined .arccosh y → -1 + y ≠ 0 →
      A * 2⁻¹ + I.fn .arccosh y * 2⁻¹ ∈ DC) :
    AntiderivHoldsUnderF I P "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
        rule15_nondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfArc.two_ne C
  simp [rule15_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, shi.head, shi.dom,
    chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  obtain ⟨ha, hi⟩ := hF
  have H := C.arccosh_neg_one hd ha
  replace hb : I.lt 0 (a * b⁻¹) ∨ a * b⁻¹ = 0 :=
    hb.2.imp_right fun h => by rcases h with h | h <;> simp [h]
  have hv := H.v_ne
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccosh_roots (r₁ := -2 + d * v ^ 2) (r₂ := d * v ^ 2) h (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccosh (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    filter_upwards [ha.eventually_nhds, hv] with v hh h0
    have h1 := C.ch.ne _ _ v hh (half_square_deriv _ d v) (by simp [h02, hd, h0])
    convert hDC _ _ hb hh.self_of_nhds h1 using 1
    field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.chi_pair shi chi hDS hb0 (H.du (a := a) (b := b)) rfl hu.self_of_nhds
    hD.self_of_nhds
  have h := H.int_inv_sq (g := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) (h := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (scaled' (l := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) e1 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.fn .cosh (θ v * 2⁻¹) * v⁻¹)
      := by
    rw [HalfArc.over_root C h5.2.2.2.1 h6]; field_simp
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2.2 +
    (((b ^ 2)⁻¹ * 2⁻¹) * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.fn
        .sinh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 -
    (I.fn .sinh (θ v * 2⁻¹) * I.fn .cosh (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) *
        C.fn.half

/-- RUBI 7.2.6 #15 with the added condition, over ℝ. -/
theorem rule15_nondegenerate_v2fractional_real : CRule.HoldsFX rule15_nondegenerate.heads
    rule15_nondegenerate .real :=
  ⟨by simp [Supported, rule15_nondegenerate.heads, rule15.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rule15_nondegenerate_holdsF (PowerCalc.realWith E) (HalfCalc.real E)
      (S8_5.sinhIntegralCalc_real (hE.single (by simp [rule15_nondegenerate.heads, rule15.heads])))
      (S8_5.coshIntegralCalc_real (hE.single (by simp [rule15_nondegenerate.heads, rule15.heads])))
      (fun _ => trivial)
      (arccosh_arg_real E)⟩

/-- RUBI 7.2.6 #15 with the added condition, over ℂ. -/
theorem rule15_nondegenerate_v2fractional_complex : CRule.HoldsFX rule15_nondegenerate.heads
    rule15_nondegenerate .complex :=
  ⟨by simp [Supported, rule15_nondegenerate.heads, rule15.heads, Heads.sinhIntegral,
      Heads.coshIntegral],
    fun E hE => rule15_nondegenerate_holdsF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (S8_5.sinhIntegralCalc_complex (hE.single (by simp [rule15_nondegenerate.heads,
          rule15.heads])))
      (S8_5.coshIntegralCalc_complex (hE.single (by simp [rule15_nondegenerate.heads,
          rule15.heads])))
      (fun _ => trivial)
      (arccosh_arg_complex E)⟩

end OSR.Rubi.S7_2_6
