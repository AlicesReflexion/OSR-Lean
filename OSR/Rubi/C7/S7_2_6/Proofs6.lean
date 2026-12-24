module

public import OSR.Rubi.C7.S7_2_6.Stated3
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitCoefficient

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: powers of `a + b θ` with `Erf` and `Erfi`

`θ` is `arccosh (±1 + d x²)`.  The integrals are those of `OSR.Toolkit.HalfAngles`. -/

namespace OSR.Rubi.S7_2_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {GE GEi : 𝕜 → 𝕜}

/-- RUBI 7.2.6 #5 with the added condition, in any interpretation with these laws. -/
theorem rule5_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hE : IsErf I GE)
    (hEi : IsErfi I GEi) :
    rule5_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule5_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _), mul_comm (I.root (2 * b) 2)⁻¹]
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.arccosh_one hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.u_ne C hb0 (one_ne_zero) hr
  have c1 := S.root (S.mul C.two_pos hb).1
  have c2 := S.root hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.p_near, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := S.erf_pair C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := erf_combinations e1 e2
  have h := H.int_root (g := -2 * d⁻¹) hR
    (scaled (l := -(I.root b 2 * d⁻¹)) e2 (by
      have h5 := c2.2
      field_simp))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  have h5 : I.fn .sinh (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = 2⁻¹ * v := by
    rw [h3]; field_simp
  linear_combination (2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- RUBI 7.2.6 #5 with the added condition, over ℝ. -/
theorem rule5_nondegenerate_v2fractional_real : CRule.HoldsFX rule5_nondegenerate.heads
    rule5_nondegenerate .real :=
  ⟨by simp [Supported, rule5_nondegenerate.heads, rule5.heads, Heads.erf, Heads.erfi],
    fun E hE => rule5_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsErf.real (by simp [rule5_nondegenerate.heads, rule5.heads]) hE)
      (IsErfi.real (by simp [rule5_nondegenerate.heads, rule5.heads]) hE)⟩

/-- RUBI 7.2.6 #5 with the added condition, over ℂ. -/
theorem rule5_nondegenerate_v2fractional_complex : CRule.HoldsFX rule5_nondegenerate.heads
    rule5_nondegenerate .complex :=
  ⟨by simp [Supported, rule5_nondegenerate.heads, rule5.heads, Heads.erf, Heads.erfi],
    fun E hE => rule5_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsErf.complex (by simp [rule5_nondegenerate.heads, rule5.heads]) hE)
      (IsErfi.complex (by simp [rule5_nondegenerate.heads, rule5.heads]) hE)⟩

/-- RUBI 7.2.6 #6 with the added condition, in any interpretation with these laws. -/
theorem rule6_nondegenerate_holdsF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hE : IsErf I GE) (hEi :
    IsErfi I GEi) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
        rule6_nondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfArc.two_ne C
  simp [rule6_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  simp only [mul_comm (2 : 𝕜)⁻¹ (I.fn _ _), mul_comm (I.root (2 * b) 2)⁻¹]
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨ha, hr⟩ := hF
  have H := C.arccosh_neg_one hd ha
  have hv := H.v_ne
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.u_ne C hb0 (one_ne_zero) hr
  have c1 := S.root (S.mul C.two_pos hb).1
  have c2 := S.root hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.p_near, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := S.erf_pair C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := erf_combinations e1 e2
  have h := H.int_root (g := -2 * d⁻¹) hR
    (scaled (l := -(I.root b 2 * d⁻¹)) e1 (by
      have h5 := c2.2
      field_simp))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  have h5 : I.fn .cosh (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = 2⁻¹ * v := by
    rw [h3]; field_simp
  linear_combination (2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- RUBI 7.2.6 #6 with the added condition, over ℝ. -/
theorem rule6_nondegenerate_v2fractional_real : CRule.HoldsFX rule6_nondegenerate.heads
    rule6_nondegenerate .real :=
  ⟨by simp [Supported, rule6_nondegenerate.heads, rule6.heads, Heads.erf, Heads.erfi],
    fun E hE => rule6_nondegenerate_holdsF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsErf.real (by simp [rule6_nondegenerate.heads, rule6.heads]) hE)
      (IsErfi.real (by simp [rule6_nondegenerate.heads, rule6.heads]) hE)⟩

/-- RUBI 7.2.6 #6 with the added condition, over ℂ. -/
theorem rule6_nondegenerate_v2fractional_complex : CRule.HoldsFX rule6_nondegenerate.heads
    rule6_nondegenerate .complex :=
  ⟨by simp [Supported, rule6_nondegenerate.heads, rule6.heads, Heads.erf, Heads.erfi],
    fun E hE => rule6_nondegenerate_holdsF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsErf.complex (by simp [rule6_nondegenerate.heads, rule6.heads]) hE)
      (IsErfi.complex (by simp [rule6_nondegenerate.heads, rule6.heads]) hE)⟩

/-- RUBI 7.2.6 #10 with the added condition, in any interpretation with these laws. -/
theorem rule10_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hE : IsErf I GE)
    (hEi : IsErfi I GEi) :
    rule10_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule10_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.arccosh_one hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have c1 := S.root (S.mul C.two_pos hb).1
  have c2 := S.root hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.p_near, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.erf_pair C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := erf_combinations e1 e2
  have h := H.int_inv_root C (g := 2 * d⁻¹ * b⁻¹) hr1.self_of_nhds
    (scaled (l := d⁻¹ * (I.root b 2)⁻¹) e1 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp
      linear_combination -h6))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- RUBI 7.2.6 #10 with the added condition, over ℝ. -/
theorem rule10_nondegenerate_v2fractional_real : CRule.HoldsFX rule10_nondegenerate.heads
    rule10_nondegenerate .real :=
  ⟨by simp [Supported, rule10_nondegenerate.heads, rule10.heads, Heads.erf, Heads.erfi],
    fun E hE => rule10_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsErf.real (by simp [rule10_nondegenerate.heads, rule10.heads]) hE)
      (IsErfi.real (by simp [rule10_nondegenerate.heads, rule10.heads]) hE)⟩

/-- RUBI 7.2.6 #10 with the added condition, over ℂ. -/
theorem rule10_nondegenerate_v2fractional_complex : CRule.HoldsFX rule10_nondegenerate.heads
    rule10_nondegenerate .complex :=
  ⟨by simp [Supported, rule10_nondegenerate.heads, rule10.heads, Heads.erf, Heads.erfi],
    fun E hE => rule10_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsErf.complex (by simp [rule10_nondegenerate.heads, rule10.heads]) hE)
      (IsErfi.complex (by simp [rule10_nondegenerate.heads, rule10.heads]) hE)⟩

/-- RUBI 7.2.6 #11 with the added condition, in any interpretation with these laws. -/
theorem rule11_nondegenerate_holdsF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hE : IsErf I GE) (hEi :
    IsErfi I GEi) :
    AntiderivHoldsUnderF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
        rule11_nondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfArc.two_ne C
  simp [rule11_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hi⟩ := hF
  have H := C.arccosh_neg_one hd ha
  have hv := H.v_ne
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have c1 := S.root (S.mul C.two_pos hb).1
  have c2 := S.root hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.p_near, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.erf_pair C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := erf_combinations e1 e2
  have h := H.int_inv_root C (g := 2 * d⁻¹ * b⁻¹) hr1.self_of_nhds
    (scaled (l := d⁻¹ * (I.root b 2)⁻¹) e2 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp
      linear_combination -h6))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- RUBI 7.2.6 #11 with the added condition, over ℝ. -/
theorem rule11_nondegenerate_v2fractional_real : CRule.HoldsFX rule11_nondegenerate.heads
    rule11_nondegenerate .real :=
  ⟨by simp [Supported, rule11_nondegenerate.heads, rule11.heads, Heads.erf, Heads.erfi],
    fun E hE => rule11_nondegenerate_holdsF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsErf.real (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)
      (IsErfi.real (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)⟩

/-- RUBI 7.2.6 #11 with the added condition, over ℂ. -/
theorem rule11_nondegenerate_v2fractional_complex : CRule.HoldsFX rule11_nondegenerate.heads
    rule11_nondegenerate .complex :=
  ⟨by simp [Supported, rule11_nondegenerate.heads, rule11.heads, Heads.erf, Heads.erfi],
    fun E hE => rule11_nondegenerate_holdsF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsErf.complex (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)
      (IsErfi.complex (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)⟩

/-- RUBI 7.2.6 #12 with the added condition, in any interpretation with these laws. -/
theorem rule12_nondegenerate_holdsShapeF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hE : IsErf I GE)
    (hEi : IsErfi I GEi) :
    rule12_nondegenerate.HoldsShapeF I P := by
  refine ⟨excludedIsolated_var, antiderivHoldsUnderF_away.2 fun env hcs t hF => ?_⟩
  have h02 := HalfArc.two_ne C
  simp [NearAway, rule12_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, I.toInt?_eq, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.arccosh_one hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccosh_roots (r₁ := d * v ^ 2) (r₂ := 2 + d * v ^ 2) h (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne h1 h2
  have c1 := S.root (S.mul C.two_pos hb).1
  have c2 := S.root hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have c4 := S.power hb (3 * 2⁻¹)
  have c6 : P.pow b (3 * 2⁻¹) ≠ 0 := by
    rw [(C.three_half _ c4).2]; exact mul_ne_zero hb0 c2.2
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c3, c4, c6]
      | (filter_upwards [hv, H.p_near, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.erf_pair C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := erf_combinations e1 e2
  have h := H.int_three_half C (g := 2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(2 * d⁻¹ * b⁻¹)) hb0
      hr.self_of_nhds hu.self_of_nhds
    (scaled (l := d⁻¹ * (b * I.root b 2)⁻¹) e2 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp
      linear_combination -h6))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2.2

/-- RUBI 7.2.6 #12 with the added condition, over ℝ. -/
theorem rule12_nondegenerate_v2fractional_real : CRule.HoldsFX rule12_nondegenerate.heads
    rule12_nondegenerate .real :=
  ⟨by simp [Supported, rule12_nondegenerate.heads, rule12.heads, Heads.erf, Heads.erfi],
    fun E hE => rule12_nondegenerate_holdsShapeF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsErf.real (by simp [rule12_nondegenerate.heads, rule12.heads]) hE)
      (IsErfi.real (by simp [rule12_nondegenerate.heads, rule12.heads]) hE)⟩

/-- RUBI 7.2.6 #12 with the added condition, over ℂ. -/
theorem rule12_nondegenerate_v2fractional_complex : CRule.HoldsFX rule12_nondegenerate.heads
    rule12_nondegenerate .complex :=
  ⟨by simp [Supported, rule12_nondegenerate.heads, rule12.heads, Heads.erf, Heads.erfi],
    fun E hE => rule12_nondegenerate_holdsShapeF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsErf.complex (by simp [rule12_nondegenerate.heads, rule12.heads]) hE)
      (IsErfi.complex (by simp [rule12_nondegenerate.heads, rule12.heads]) hE)⟩

/-- RUBI 7.2.6 #13 with the added condition, in any interpretation with these laws. -/
theorem rule13_nondegenerate_holdsF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P) (hE : IsErf I GE) (hEi :
    IsErfi I GEi) :
    AntiderivHoldsUnderF I P "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
        rule13_nondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfArc.two_ne C
  simp [rule13_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, I.toInt?_eq, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hp⟩, hi⟩ := hF
  have H := C.arccosh_neg_one hd ha
  have hv := H.v_ne
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.arccosh_roots (r₁ := -2 + d * v ^ 2) (r₂ := d * v ^ 2) h (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne h1 h2
  have c1 := S.root (S.mul C.two_pos hb).1
  have c2 := S.root hb
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have c4 := S.power hb (3 * 2⁻¹)
  have c6 : P.pow b (3 * 2⁻¹) ≠ 0 := by
    rw [(C.three_half _ c4).2]; exact mul_ne_zero hb0 c2.2
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c1, c3, c4, c6]
      | (filter_upwards [hv, H.p_near, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.erf_pair C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := erf_combinations e1 e2
  have h := H.int_three_half C (g := 2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(2 * d⁻¹ * b⁻¹)) hb0
      hr.self_of_nhds hu.self_of_nhds
    (scaled (l := d⁻¹ * (b * I.root b 2)⁻¹) e1 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp
      linear_combination -h6))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2.2

/-- RUBI 7.2.6 #13 with the added condition, over ℝ. -/
theorem rule13_nondegenerate_v2fractional_real : CRule.HoldsFX rule13_nondegenerate.heads
    rule13_nondegenerate .real :=
  ⟨by simp [Supported, rule13_nondegenerate.heads, rule13.heads, Heads.erf, Heads.erfi],
    fun E hE => rule13_nondegenerate_holdsF (PowerCalc.realWith E) (HalfCalc.real E) (RadicandCalc.real E)
      (IsErf.real (by simp [rule13_nondegenerate.heads, rule13.heads]) hE)
      (IsErfi.real (by simp [rule13_nondegenerate.heads, rule13.heads]) hE)⟩

/-- RUBI 7.2.6 #13 with the added condition, over ℂ. -/
theorem rule13_nondegenerate_v2fractional_complex : CRule.HoldsFX rule13_nondegenerate.heads
    rule13_nondegenerate .complex :=
  ⟨by simp [Supported, rule13_nondegenerate.heads, rule13.heads, Heads.erf, Heads.erfi],
    fun E hE => rule13_nondegenerate_holdsF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsErf.complex (by simp [rule13_nondegenerate.heads, rule13.heads]) hE)
      (IsErfi.complex (by simp [rule13_nondegenerate.heads, rule13.heads]) hE)⟩

end OSR.Rubi.S7_2_6
