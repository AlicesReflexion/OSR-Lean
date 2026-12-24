module

public import OSR.Rubi.C5.S5_1_6.Stated3
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitCoefficient

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: powers of `a + b θ` with `FresnelC` and `FresnelS`

`θ` is `arccos (±1 + d x²)` or `arcsin (c + d x²)` with `c² = 1`.  The integrals are those of
`OSR.Toolkit.HalfAngles`. -/

namespace OSR.Rubi.S5_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {GS GC : 𝕜 → 𝕜}

/-- RUBI 5.1.6 #10 with the added condition, in any interpretation with these laws. -/
theorem rule10_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule10_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule10_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.arccos_one hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.u_ne C hb0 (neg_ne_zero.2 one_ne_zero) hr
  have hbi := S.inv _ hb
  have c1 := S.root hbi
  have c2 := S.root (S.mul_right (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.root (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.mul_right (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2]
      | (filter_upwards [hv, H.p_near, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := C.fresnel_pair (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_root (g := 2 * d⁻¹) hR
    (scaled (l := 2 * d⁻¹ * I.root I.pi 2 * (I.root b⁻¹ 2)⁻¹) e2 (by
      rw [show 2 * d⁻¹ * I.root I.pi 2 * (I.root b⁻¹ 2)⁻¹ * I.root (b⁻¹ * I.pi⁻¹) 2 =
        2 * d⁻¹ * (I.root b⁻¹ 2)⁻¹ * (I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2) by ring, k1]
      exact inv_mul_cancel_right₀ c1.2 _))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  have h5 : I.sin (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = -2⁻¹ * v := by
    rw [h3]; field_simp
  linear_combination -(2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- RUBI 5.1.6 #10 with the added condition, over ℝ. -/
theorem rule10_nondegenerate_v2fractional_real : CRule.HoldsFX rule10_nondegenerate.heads
    rule10_nondegenerate .real :=
  ⟨by simp [Supported, rule10_nondegenerate.heads, rule10.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule10_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsFresnelS.real (by simp [rule10_nondegenerate.heads, rule10.heads]) hE)
      (IsFresnelC.real (by simp [rule10_nondegenerate.heads, rule10.heads]) hE)⟩

/-- RUBI 5.1.6 #10 with the added condition, over ℂ. -/
theorem rule10_nondegenerate_v2fractional_complex : CRule.HoldsFX rule10_nondegenerate.heads
    rule10_nondegenerate .complex :=
  ⟨by simp [Supported, rule10_nondegenerate.heads, rule10.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule10_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsFresnelS.complex (by simp [rule10_nondegenerate.heads, rule10.heads]) hE)
      (IsFresnelC.complex (by simp [rule10_nondegenerate.heads, rule10.heads]) hE)⟩

/-- RUBI 5.1.6 #11 with the added condition, in any interpretation with these laws. -/
theorem rule11_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule11_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule11_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _)]
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.arccos_neg_one hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.u_ne C hb0 (neg_ne_zero.2 one_ne_zero) hr
  have hbi := S.inv _ hb
  have c1 := S.root hbi
  have c2 := S.root (S.mul_right (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.root (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.mul_right (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2]
      | (filter_upwards [hv, H.p_near, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := C.fresnel_pair (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_root (g := -2 * d⁻¹) hR
    (scaled (l := -2 * d⁻¹ * I.root I.pi 2 * (I.root b⁻¹ 2)⁻¹) e1 (by
      rw [show -2 * d⁻¹ * I.root I.pi 2 * (I.root b⁻¹ 2)⁻¹ * I.root (b⁻¹ * I.pi⁻¹) 2 =
        -2 * d⁻¹ * (I.root b⁻¹ 2)⁻¹ * (I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2) by ring, k1]
      exact inv_mul_cancel_right₀ c1.2 _))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  have h5 : I.cos (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = 2⁻¹ * v := by
    rw [h3]; field_simp
  linear_combination (2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- RUBI 5.1.6 #11 with the added condition, over ℝ. -/
theorem rule11_nondegenerate_v2fractional_real : CRule.HoldsFX rule11_nondegenerate.heads
    rule11_nondegenerate .real :=
  ⟨by simp [Supported, rule11_nondegenerate.heads, rule11.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule11_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsFresnelS.real (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)
      (IsFresnelC.real (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)⟩

/-- RUBI 5.1.6 #11 with the added condition, over ℂ. -/
theorem rule11_nondegenerate_v2fractional_complex : CRule.HoldsFX rule11_nondegenerate.heads
    rule11_nondegenerate .complex :=
  ⟨by simp [Supported, rule11_nondegenerate.heads, rule11.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule11_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsFresnelS.complex (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)
      (IsFresnelC.complex (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)⟩

/-- RUBI 5.1.6 #18 with the added condition, in any interpretation with these laws. -/
theorem rule18_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule18_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule18_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.arccos_one hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have hbi := S.inv _ hb
  have c1 := S.root hbi
  have c2 := S.root (S.mul_right (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.root (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.mul_right (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have k4 := (S.mul C.pi_pos hbi).2
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c2, c3]
      | (filter_upwards [hv, H.p_near, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.fresnel_pair (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_inv_root C (g := -(2 * d⁻¹ * b⁻¹)) hr1.self_of_nhds
    (scaled (l := -2 * d⁻¹ * I.root (I.pi * b⁻¹) 2) e1 (by
      rw [k4]
      linear_combination -2 * d⁻¹ * I.root b⁻¹ 2 * k1 - 2 * d⁻¹ * k2))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- RUBI 5.1.6 #18 with the added condition, over ℝ. -/
theorem rule18_nondegenerate_v2fractional_real : CRule.HoldsFX rule18_nondegenerate.heads
    rule18_nondegenerate .real :=
  ⟨by simp [Supported, rule18_nondegenerate.heads, rule18.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule18_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsFresnelS.real (by simp [rule18_nondegenerate.heads, rule18.heads]) hE)
      (IsFresnelC.real (by simp [rule18_nondegenerate.heads, rule18.heads]) hE)⟩

/-- RUBI 5.1.6 #18 with the added condition, over ℂ. -/
theorem rule18_nondegenerate_v2fractional_complex : CRule.HoldsFX rule18_nondegenerate.heads
    rule18_nondegenerate .complex :=
  ⟨by simp [Supported, rule18_nondegenerate.heads, rule18.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule18_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsFresnelS.complex (by simp [rule18_nondegenerate.heads, rule18.heads]) hE)
      (IsFresnelC.complex (by simp [rule18_nondegenerate.heads, rule18.heads]) hE)⟩

/-- RUBI 5.1.6 #19 with the added condition, in any interpretation with these laws. -/
theorem rule19_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule19_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule19_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.arccos_neg_one hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have hbi := S.inv _ hb
  have c1 := S.root hbi
  have c2 := S.root (S.mul_right (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.root (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.mul_right (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have k4 := (S.mul C.pi_pos hbi).2
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c2, c3]
      | (filter_upwards [hv, H.p_near, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.fresnel_pair (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_inv_root C (g := -(2 * d⁻¹ * b⁻¹)) hr1.self_of_nhds
    (scaled (l := -2 * d⁻¹ * I.root (I.pi * b⁻¹) 2) e2 (by
      rw [k4]
      linear_combination -2 * d⁻¹ * I.root b⁻¹ 2 * k1 - 2 * d⁻¹ * k2))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- RUBI 5.1.6 #19 with the added condition, over ℝ. -/
theorem rule19_nondegenerate_v2fractional_real : CRule.HoldsFX rule19_nondegenerate.heads
    rule19_nondegenerate .real :=
  ⟨by simp [Supported, rule19_nondegenerate.heads, rule19.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule19_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsFresnelS.real (by simp [rule19_nondegenerate.heads, rule19.heads]) hE)
      (IsFresnelC.real (by simp [rule19_nondegenerate.heads, rule19.heads]) hE)⟩

/-- RUBI 5.1.6 #19 with the added condition, over ℂ. -/
theorem rule19_nondegenerate_v2fractional_complex : CRule.HoldsFX rule19_nondegenerate.heads
    rule19_nondegenerate .complex :=
  ⟨by simp [Supported, rule19_nondegenerate.heads, rule19.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule19_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsFresnelS.complex (by simp [rule19_nondegenerate.heads, rule19.heads]) hE)
      (IsFresnelC.complex (by simp [rule19_nondegenerate.heads, rule19.heads]) hE)⟩

/-- RUBI 5.1.6 #21 with the added condition, in any interpretation with these laws. -/
theorem rule21_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule21_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule21_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, I.toInt?_eq, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.arccos_one hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccos_roots (r₁ := -(d * v ^ 2)) (r₂ := 2 + d * v ^ 2)
      (r₃ := -(2 * d * v ^ 2) + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne h1 h2
  have c4 := S.power (S.inv _ hb) (3 * 2⁻¹)
  have hbi := S.inv _ hb
  have c1 := S.root hbi
  have c2 := S.root (S.mul_right (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.root (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.mul_right (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c2, c4]
      | (filter_upwards [hv, H.p_near, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.fresnel_pair (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_three_half C (g := 2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := 2 * d⁻¹ * b⁻¹) hb0 hr.self_of_nhds
      hu.self_of_nhds
    (scaled (l := 2 * d⁻¹ * (b⁻¹ * I.root b⁻¹ 2) * I.root I.pi 2) e2 (by
      linear_combination 2 * d⁻¹ * b⁻¹ * I.root b⁻¹ 2 * k1 + 2 * d⁻¹ * b⁻¹ * k2))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  rw [(C.three_half _ c4).2]
  linear_combination ((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2

/-- RUBI 5.1.6 #21 with the added condition, over ℝ. -/
theorem rule21_nondegenerate_v2fractional_real : CRule.HoldsFX rule21_nondegenerate.heads
    rule21_nondegenerate .real :=
  ⟨by simp [Supported, rule21_nondegenerate.heads, rule21.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule21_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsFresnelS.real (by simp [rule21_nondegenerate.heads, rule21.heads]) hE)
      (IsFresnelC.real (by simp [rule21_nondegenerate.heads, rule21.heads]) hE)⟩

/-- RUBI 5.1.6 #21 with the added condition, over ℂ. -/
theorem rule21_nondegenerate_v2fractional_complex : CRule.HoldsFX rule21_nondegenerate.heads
    rule21_nondegenerate .complex :=
  ⟨by simp [Supported, rule21_nondegenerate.heads, rule21.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule21_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsFresnelS.complex (by simp [rule21_nondegenerate.heads, rule21.heads]) hE)
      (IsFresnelC.complex (by simp [rule21_nondegenerate.heads, rule21.heads]) hE)⟩

/-- RUBI 5.1.6 #22 with the added condition, in any interpretation with these laws. -/
theorem rule22_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule22_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule22_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, I.toInt?_eq, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.arccos_neg_one hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccos_roots (r₁ := 2 - d * v ^ 2) (r₂ := d * v ^ 2)
      (r₃ := 2 * d * v ^ 2 + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne h1 h2
  have c4 := S.power (S.inv _ hb) (3 * 2⁻¹)
  have hbi := S.inv _ hb
  have c1 := S.root hbi
  have c2 := S.root (S.mul_right (C.pos.inv _ C.pi_pos) hbi)
  have c3 := S.root (S.mul C.pi_pos hbi).1
  have k1 : I.root I.pi 2 * I.root (b⁻¹ * I.pi⁻¹) 2 = I.root b⁻¹ 2 := by
    rw [← (S.mul C.pi_pos (S.mul_right (C.pos.inv _ C.pi_pos) hbi)).2]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c2, c4]
      | (filter_upwards [hv, H.p_near, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.fresnel_pair (c := 1) hS hC hb0 (one_pow 2)
    (by rw [k3, one_mul]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations_one e1 e2
  have h := H.int_three_half C (g := -2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := 2 * d⁻¹ * b⁻¹) hb0
      hr.self_of_nhds hu.self_of_nhds
    (scaled (l := -2 * d⁻¹ * (b⁻¹ * I.root b⁻¹ 2) * I.root I.pi 2) e1 (by
      linear_combination -2 * d⁻¹ * b⁻¹ * I.root b⁻¹ 2 * k1 - 2 * d⁻¹ * b⁻¹ * k2))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  rw [(C.three_half _ c4).2]
  linear_combination ((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2

/-- RUBI 5.1.6 #22 with the added condition, over ℝ. -/
theorem rule22_nondegenerate_v2fractional_real : CRule.HoldsFX rule22_nondegenerate.heads
    rule22_nondegenerate .real :=
  ⟨by simp [Supported, rule22_nondegenerate.heads, rule22.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule22_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsFresnelS.real (by simp [rule22_nondegenerate.heads, rule22.heads]) hE)
      (IsFresnelC.real (by simp [rule22_nondegenerate.heads, rule22.heads]) hE)⟩

/-- RUBI 5.1.6 #22 with the added condition, over ℂ. -/
theorem rule22_nondegenerate_v2fractional_complex : CRule.HoldsFX rule22_nondegenerate.heads
    rule22_nondegenerate .complex :=
  ⟨by simp [Supported, rule22_nondegenerate.heads, rule22.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule22_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsFresnelS.complex (by simp [rule22_nondegenerate.heads, rule22.heads]) hE)
      (IsFresnelC.complex (by simp [rule22_nondegenerate.heads, rule22.heads]) hE)⟩

/-- RUBI 5.1.6 #9 with the added condition, in any interpretation with these laws. -/
theorem rule9_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule9_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule9_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.arcsin_unit hv.self_of_nhds hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.u_ne C hb0 (h02) hr
  have hbi : I.lt 0 (c * b⁻¹) := by
    have h := C.pos.mul _ _ hb (C.pos.inv _ (C.pos.mul _ _ hb hb))
    rwa [show c * b * (c * b * (c * b))⁻¹ = c * b⁻¹ by
      field_simp; linear_combination -hc] at h
  have hbp := C.pos.mul _ _ hbi (C.pos.inv _ C.pi_pos)
  rw [mul_assoc] at hbp
  have c1 := C.root_pos _ hbi
  have c2 := C.root_pos _ hbp
  have k1 : I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 = I.root (c * b⁻¹) 2 := by
    rw [← C.root_mul _ _ C.pi_pos hbp]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1, c2]
      | (filter_upwards [hv, H.p_near, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := C.fresnel_pair hS hC hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations hc e1 e2
  have h := H.int_root (g := c * d⁻¹) hR
    (scaled (l := c * d⁻¹ * I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹) e1 (by
      rw [show c * d⁻¹ * I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹ * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 =
        c * d⁻¹ * (I.root (c * b⁻¹) 2)⁻¹ * (I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2) by ring,
            k1]
      exact inv_mul_cancel_right₀ c1.2 _))
    (by field_simp; linear_combination -hc)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.flip] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, unit_inv hc hd]
  linear_combination -(I.root I.pi 2 * (I.root (c * b⁻¹) 2)⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 *
        I.root (a + b * θ v) 2) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GS
        (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #9 with the added condition, over ℝ. -/
theorem rule9_nondegenerate_v2fractional_real : CRule.HoldsFX rule9_nondegenerate.heads
    rule9_nondegenerate .real :=
  ⟨by simp [Supported, rule9_nondegenerate.heads, rule9.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule9_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (IsFresnelS.real (by simp [rule9_nondegenerate.heads, rule9.heads]) hE)
      (IsFresnelC.real (by simp [rule9_nondegenerate.heads, rule9.heads]) hE)⟩

/-- RUBI 5.1.6 #9 with the added condition, over ℂ. -/
theorem rule9_nondegenerate_v2fractional_complex : CRule.HoldsFX rule9_nondegenerate.heads
    rule9_nondegenerate .complex :=
  ⟨by simp [Supported, rule9_nondegenerate.heads, rule9.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule9_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (IsFresnelS.complex (by simp [rule9_nondegenerate.heads, rule9.heads]) hE)
      (IsFresnelC.complex (by simp [rule9_nondegenerate.heads, rule9.heads]) hE)⟩

/-- RUBI 5.1.6 #17 with the added condition, in any interpretation with these laws. -/
theorem rule17_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule17_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule17_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.arcsin_unit hv.self_of_nhds hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have hbi : I.lt 0 (c * b⁻¹) := by
    have h := C.pos.mul _ _ hb (C.pos.inv _ (C.pos.mul _ _ hb hb))
    rwa [show c * b * (c * b * (c * b))⁻¹ = c * b⁻¹ by
      field_simp; linear_combination -hc] at h
  have hbc := hb
  rw [mul_comm] at hbc
  have c1 := C.root_pos _ hbc
  have k2 := C.inv.root_sq _ c1.1
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  have k3 := C.sign.rootPi_sq
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1, hpi1]
      | (filter_upwards [hv, H.p_near, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.fresnel_pair (m := (I.root I.pi 2)⁻¹ * (I.root (b * c) 2)⁻¹) hS hC hb0 hc
    (by
      rw [mul_pow, inv_pow, inv_pow, k3, k2]
      have := C.sign.pi_ne
      field_simp
      linear_combination -hc) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations hc e1 e2
  have h := H.int_inv_root C (g := d⁻¹ * b⁻¹) hr1.self_of_nhds
    (scaled (l := c * d⁻¹ * I.root I.pi 2 * (I.root (b * c) 2)⁻¹) e2 (by
      have h7 := c1.2
      generalize I.root (b * c) 2 = r at *
      field_simp
      linear_combination -k2))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.flip] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, unit_inv hc hd]
  linear_combination -(I.root I.pi 2 * (I.root (b * c) 2)⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC ((I.root I.pi 2)⁻¹ * (I.root (b *
        c) 2)⁻¹ * I.root (a + b * θ v) 2) + (I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹)))
        * GS ((I.root I.pi 2)⁻¹ * (I.root (b * c) 2)⁻¹ * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #17 with the added condition, over ℝ. -/
theorem rule17_nondegenerate_v2fractional_real : CRule.HoldsFX rule17_nondegenerate.heads
    rule17_nondegenerate .real :=
  ⟨by simp [Supported, rule17_nondegenerate.heads, rule17.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule17_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (IsFresnelS.real (by simp [rule17_nondegenerate.heads, rule17.heads]) hE)
      (IsFresnelC.real (by simp [rule17_nondegenerate.heads, rule17.heads]) hE)⟩

/-- RUBI 5.1.6 #17 with the added condition, over ℂ. -/
theorem rule17_nondegenerate_v2fractional_complex : CRule.HoldsFX rule17_nondegenerate.heads
    rule17_nondegenerate .complex :=
  ⟨by simp [Supported, rule17_nondegenerate.heads, rule17.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule17_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (IsFresnelS.complex (by simp [rule17_nondegenerate.heads, rule17.heads]) hE)
      (IsFresnelC.complex (by simp [rule17_nondegenerate.heads, rule17.heads]) hE)⟩

/-- RUBI 5.1.6 #20 with the added condition, in any interpretation with these laws. -/
theorem rule20_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P) (hS : IsFresnelS I
    GS) (hC : IsFresnelC I GC) :
    rule20_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule20_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, I.toInt?_eq, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _)]
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.arcsin_unit hv.self_of_nhds hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arcsin_root (r := -(2 * c * d * v ^ 2) + -(d ^ 2 * v ^ 4)) hc h (by linear_combination hc)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne h1 h2
  have hbi : I.lt 0 (c * b⁻¹) := by
    have h := C.pos.mul _ _ hb (C.pos.inv _ (C.pos.mul _ _ hb hb))
    rwa [show c * b * (c * b * (c * b))⁻¹ = c * b⁻¹ by
      field_simp; linear_combination -hc] at h
  have hbp := C.pos.mul _ _ hbi (C.pos.inv _ C.pi_pos)
  rw [mul_assoc] at hbp
  have c1 := C.root_pos _ hbi
  have c2 := C.root_pos _ hbp
  have k1 : I.root I.pi 2 * I.root (c * (b⁻¹ * I.pi⁻¹)) 2 = I.root (c * b⁻¹) 2 := by
    rw [← C.root_mul _ _ C.pi_pos hbp]
    congr 1
    have := C.sign.pi_ne
    field_simp
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2.1
  have c4 := C.three_half_pos _ hbi
  have hpi := C.sign.rootPi
  have hpi1 := C.sign.rootPi_ne
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, hc0, c2, c4]
      | (filter_upwards [hv, H.p_near, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := C.fresnel_pair hS hC hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := C.trig_combinations hc e1 e2
  have h := H.int_three_half C (g := c * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(d⁻¹ * b⁻¹)) hb0 hr.self_of_nhds
      hu.self_of_nhds
    (scaled (l := c * d⁻¹ * (c * b⁻¹ * I.root (c * b⁻¹) 2) * I.root I.pi 2) e1 (by
      linear_combination c ^ 2 * d⁻¹ * b⁻¹ * I.root (c * b⁻¹) 2 * k1 + c ^ 2 * d⁻¹ * b⁻¹ * k2 +
        c * d⁻¹ * b⁻¹ * b⁻¹ * hc))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.flip] with v h3 h4 h5 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, unit_inv hc hd]
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2 - (c * b⁻¹ * I.root
      (c * b⁻¹) 2 * I.root I.pi 2 *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * GC (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 *
        I.root (a + b * θ v) 2) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * GS
        (I.root (c * (b⁻¹ * I.pi⁻¹)) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 5.1.6 #20 with the added condition, over ℝ. -/
theorem rule20_nondegenerate_v2fractional_real : CRule.HoldsFX rule20_nondegenerate.heads
    rule20_nondegenerate .real :=
  ⟨by simp [Supported, rule20_nondegenerate.heads, rule20.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule20_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E)
      (IsFresnelS.real (by simp [rule20_nondegenerate.heads, rule20.heads]) hE)
      (IsFresnelC.real (by simp [rule20_nondegenerate.heads, rule20.heads]) hE)⟩

/-- RUBI 5.1.6 #20 with the added condition, over ℂ. -/
theorem rule20_nondegenerate_v2fractional_complex : CRule.HoldsFX rule20_nondegenerate.heads
    rule20_nondegenerate .complex :=
  ⟨by simp [Supported, rule20_nondegenerate.heads, rule20.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule20_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (IsFresnelS.complex (by simp [rule20_nondegenerate.heads, rule20.heads]) hE)
      (IsFresnelC.complex (by simp [rule20_nondegenerate.heads, rule20.heads]) hE)⟩

end OSR.Rubi.S5_1_6
