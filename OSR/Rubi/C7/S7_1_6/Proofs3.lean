module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.C7.S7_1_6.Stated3
public import OSR.Toolkit.HalfAnglesImaginary
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitCoefficient

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {GS GC GE GEi : 𝕜 → 𝕜}

/-- RUBI 7.1.6 #5 with the added condition, in any interpretation with these laws. -/
theorem rule5_nondegenerate_holdsF (K : PowerCalc I P) (C : HalfCalc I P) (U : UnitCalc I P)
    (hS : IsFresnelS I GS) (hC : IsFresnelC I GC) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
      rule5_nondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfArc.two_ne C
  simp [rule5_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  obtain ⟨ha, hr⟩ := hF
  have ht : t ≠ 0 := by
    rintro rfl
    exact (C.inv.arcsinh_root _ ha.self_of_nhds).2 (by linear_combination hc)
  have hv := eventually_ne_nhds ht
  have H := C.arcsinh_unit ht hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.u_ne C hb0 h02 hr
  have hU := U.root _ _ hc hb
  simp only [neg_mul] at hU
  obtain ⟨c1, c2, k1, c4⟩ := hU
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2
  have hpi := C.sign.rootPi
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1]
      | (filter_upwards [hv, H.p_near, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu
  have e1 := C.fresnel_unit hS hC (U.trig _ hc) hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  have h := H.int_root (g := c * d⁻¹) hR
    (scaled (l := c * d⁻¹ * I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹) e1 (by
      rw [show c * d⁻¹ * I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹ *
        I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 = c * d⁻¹ *
          (I.root I.pi 2 * I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2) * (I.root (-(c * b⁻¹)) 2)⁻¹ by ring,
        k1]
      exact mul_inv_cancel_right₀ c1.2 _))
    (by field_simp; linear_combination hc)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hv, H.flip] with v h4 h6
  have h7 : v * (I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹))⁻¹ =
      -(c * d⁻¹) * ((I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹)) * v⁻¹) := by
    rw [h6]
    have h8 : (c * d)⁻¹ = -(c * d⁻¹) := by
      field_simp
      linear_combination hc
    rw [h8]
  linear_combination -(I.root I.pi 2 * (I.root (-(c * b⁻¹)) 2)⁻¹ *
    ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -(c * I.fn .sinh (a * (b⁻¹ * 2⁻¹)))) *
        GC (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2) -
      (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + c * I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        GS (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 7.1.6 #8 with the added condition, in any interpretation with these laws. -/
theorem rule8_nondegenerate_holdsF (K : PowerCalc I P) (C : HalfCalc I P)
    (S : RadicandCalc I P)
    (hE : IsErf I GE) (hEi : IsErfi I GEi) :
    AntiderivHoldsUnderF I P "x" rule8_nondegenerate.conditions rule8_nondegenerate.body
      rule8_nondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfArc.two_ne C
  simp [rule8_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head, hE.dom,
    hEi.head, hEi.dom, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  have hb : RootOK I b := ⟨hb.1, hb0⟩
  obtain ⟨⟨ha, hr⟩, hi⟩ := hF
  have ht : t ≠ 0 := by
    rintro rfl
    exact (C.inv.arcsinh_root _ ha.self_of_nhds).2 (by linear_combination hc)
  have hv := eventually_ne_nhds ht
  have H := C.arcsinh_unit ht hd hc ha
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have c1 := S.root hb
  have c2 := S.root (S.mul C.two_pos hb).1
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have k2 := C.inv.root_sq _ c1.1
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c1, c2, c3]
      | (filter_upwards [hv, H.p_near, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := S.erf_pair C hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  have e3 := ((e1.const_mul (c + 1)).fun_add (e2.const_mul (c + -1))).const_mul
    (-(c * d⁻¹) * (2⁻¹ * (I.root b 2)⁻¹))
  have h7 : (I.root b 2)⁻¹ * (I.root b 2)⁻¹ = b⁻¹ := by rw [← mul_inv, ← pow_two, k2]
  have h8 := C.fn.half
  have h := H.int_inv_root C (b := b) (g := d⁻¹ * b⁻¹) hr1.self_of_nhds (e3.congr_deriv (by
      generalize 2⁻¹ * (I.root (a + b * θ t) 2)⁻¹ * (b * _) = X
      generalize I.fn .cosh (θ t * 2⁻¹) = p, I.fn .sinh (θ t * 2⁻¹) = q
      linear_combination -(c * d⁻¹ * 2⁻¹ * X * (2 * c * p + 2 * q)) * h7 -
        c * d⁻¹ * b⁻¹ * X * (c * p + q) * h8 - d⁻¹ * b⁻¹ * X * p * hc))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hv, H.flip] with v h4 h6
  have h7 : v * (I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹))⁻¹ =
      -(c * d⁻¹) * ((I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹)) * v⁻¹) := by
    rw [h6]
    have h8 : (c * d)⁻¹ = -(c * d⁻¹) := by
      field_simp
      linear_combination hc
    rw [h8]
  linear_combination (2⁻¹ * (I.root b 2)⁻¹ * I.root (I.pi * 2⁻¹) 2 *
    ((c + 1) * ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        GEi (I.root (a + b * θ v) 2 * (I.root (2 * b) 2)⁻¹)) +
      (c + -1) * ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        GE (I.root (a + b * θ v) 2 * (I.root (2 * b) 2)⁻¹)))) * h7

/-- RUBI 7.1.6 #9 with the added condition, in any interpretation with these laws. -/
theorem rule9_nondegenerate_holdsF (K : PowerCalc I P) (C : HalfCalc I P) (U : UnitCalc I P)
    (hS : IsFresnelS I GS) (hC : IsFresnelC I GC) :
    AntiderivHoldsUnderF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
      rule9_nondegenerate.result := by
  intro env hcs t hF
  have h02 := HalfArc.two_ne C
  simp [rule9_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hS.head,
    hS.dom, hC.head, hC.dom, C.sign.pi_ne, h02,
    C.fn.cosh_def, C.fn.sinh_def, K.pow_neg_one, K.pow_two, I.toInt?_eq, pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0, hc0, hd, hb⟩ := hcs
  obtain ⟨⟨ha, hp⟩, hi⟩ := hF
  have ht : t ≠ 0 := by
    rintro rfl
    exact (C.inv.arcsinh_root _ ha.self_of_nhds).2 (by linear_combination hc)
  have hv := eventually_ne_nhds ht
  have H := C.arcsinh_unit ht hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, I.rootDefined (2 * c * d * v ^ 2 + d ^ 2 * v ^ 4) 2 ∧
      I.root (2 * c * d * v ^ 2 + d ^ 2 * v ^ 4) 2 =
        I.fn .cosh (I.fn .arcsinh (c + d * v ^ 2)) := ha.mono fun v h => by
    rw [C.val.cosh_arcsinh _ h, show 2 * c * d * v ^ 2 + d ^ 2 * v ^ 4 = 1 + (c + d * v ^ 2) ^ 2 by
      linear_combination -hc]
    exact ⟨(C.inv.arcsinh_root _ h).1, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne h1 h2
  have hU := U.root _ _ hc hb
  simp only [neg_mul] at hU
  obtain ⟨c1, c2, k1, c4⟩ := hU
  have k2 := C.inv.root_sq _ c1.1
  have k3 := C.inv.root_sq _ c2
  have hpi := C.sign.rootPi
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, hc0, c4]
      | (filter_upwards [hv, H.p_near, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.dR (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  have e1 := C.fresnel_unit hS hC (U.trig _ hc) hb0 hc
    (by rw [k3]; have := C.sign.pi_ne; field_simp) hR (C.inv.root_sq _ hr.self_of_nhds)
  have h := H.int_three_half C (g := -(c * d⁻¹ * (b⁻¹ * b⁻¹))) (h := -(d⁻¹ * b⁻¹)) hb0
      hr.self_of_nhds hu.self_of_nhds
    (scaled (l := c * d⁻¹ * (-(c * b⁻¹) * I.root (-(c * b⁻¹)) 2) * I.root I.pi 2) e1 (by
      linear_combination -(c ^ 2 * d⁻¹ * b⁻¹ * I.root (-(c * b⁻¹)) 2) * k1 -
        c ^ 2 * d⁻¹ * b⁻¹ * k2 + c * d⁻¹ * b⁻¹ * b⁻¹ * hc))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hv, hq, H.flip] with v h4 h5 h6
  have h7 : v * (I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹))⁻¹ =
      -(c * d⁻¹) * ((I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹)) * v⁻¹) := by
    rw [h6]
    have h8 : (c * d)⁻¹ = -(c * d⁻¹) := by
      field_simp
      linear_combination hc
    rw [h8]
  have h10 : I.fn .cosh (θ v) = (I.fn .cosh (θ v * 2⁻¹) + c * I.fn .sinh (θ v * 2⁻¹)) *
      (I.fn .cosh (θ v * 2⁻¹) + -(c * I.fn .sinh (θ v * 2⁻¹))) := by
    linear_combination (C.double (θ v)).1.1 - C.fn.hsq (θ v * 2⁻¹) +
      I.fn .sinh (θ v * 2⁻¹) ^ 2 * hc
  have h11 := h5.2.trans h10
  rw [(C.three_half _ c4).2]
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h11 -
    (-(c * b⁻¹) * I.root (-(c * b⁻¹)) 2 * I.root I.pi 2 *
    ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -(c * I.fn .sinh (a * (b⁻¹ * 2⁻¹)))) *
        GC (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2) -
      (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + c * I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
        GS (I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2 * I.root (a + b * θ v) 2))) * h7

/-- RUBI 7.1.6 #5 with the added condition, over ℂ. -/
theorem rule5_nondegenerate_v2fractional_complex : CRule.HoldsFX rule5_nondegenerate.heads
    rule5_nondegenerate .complex :=
  ⟨by simp [Supported, rule5_nondegenerate.heads, rule5.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule5_nondegenerate_holdsF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (UnitCalc.complex E)
      (IsFresnelS.complex (by simp [rule5_nondegenerate.heads, rule5.heads]) hE)
      (IsFresnelC.complex (by simp [rule5_nondegenerate.heads, rule5.heads]) hE)⟩

/-- RUBI 7.1.6 #8 with the added condition, over ℂ. -/
theorem rule8_nondegenerate_v2fractional_complex : CRule.HoldsFX rule8_nondegenerate.heads
    rule8_nondegenerate .complex :=
  ⟨by simp [Supported, rule8_nondegenerate.heads, rule8.heads, Heads.erf, Heads.erfi],
    fun E hE => rule8_nondegenerate_holdsF (PowerCalc.complexWith E) (HalfCalc.complex E) (RadicandCalc.complex E)
      (IsErf.complex (by simp [rule8_nondegenerate.heads, rule8.heads]) hE)
      (IsErfi.complex (by simp [rule8_nondegenerate.heads, rule8.heads]) hE)⟩

/-- RUBI 7.1.6 #9 with the added condition, over ℂ. -/
theorem rule9_nondegenerate_v2fractional_complex : CRule.HoldsFX rule9_nondegenerate.heads
    rule9_nondegenerate .complex :=
  ⟨by simp [Supported, rule9_nondegenerate.heads, rule9.heads, Heads.fresnelS, Heads.fresnelC],
    fun E hE => rule9_nondegenerate_holdsF (PowerCalc.complexWith E) (HalfCalc.complex E)
      (UnitCalc.complex E)
      (IsFresnelS.complex (by simp [rule9_nondegenerate.heads, rule9.heads]) hE)
      (IsFresnelC.complex (by simp [rule9_nondegenerate.heads, rule9.heads]) hE)⟩

end OSR.Rubi.S7_1_6
