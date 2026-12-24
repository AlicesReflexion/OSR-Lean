module

public import OSR.Rubi.C1.S1_1_2_3.Stated
public import OSR.Rubi.C1.S1_1_2_3.StatedCubeRoots
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.FractionalRoots
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.ReductionScale
public import OSR.Rubi.Stated.Common
public import OSR.HeadSemantics

@[expose] public section

/-! # Section 1.1.2.3: substitutions with a cube or fourth root, with absolute values -/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common

theorem rule32_corrected_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule32_corrected.conditions
      (away rule32_corrected.body rule32_corrected.excluded) rule32_corrected.result rule32_corrected.integrals
      rule32_corrected.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule32_corrected, rule32, away] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 1 4 (by decide) (by norm_num) (Laws.of_frac 1 4 (by decide) (by norm_num) hv.1.1)
  obtain ⟨ha, hb⟩ := hc
  have t0 : t ≠ 0 := hF.self_of_nhds.2
  have d0 : c + d * t ^ 2 ≠ 0 := right_ne_zero_of_mul hF.self_of_nhds.1.2
  have B0 : √(|b| / |a|) ≠ 0 := (Real.sqrt_pos.2 (div_pos (abs_pos.2 hb) (abs_pos.2 ha))).ne'
  have q : ∀ v : ℝ, √|-1 * b * v ^ 2 * a⁻¹| = √(|b| / |a|) * |v| := fun v => by
    rw [show |-1 * b * v ^ 2 * a⁻¹| = |b| / |a| * |v| ^ 2 by
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_pow]; simp only [abs_neg, abs_one, one_mul]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg v)]
  have t1 := abs_ne_zero.2 t0
  obtain ⟨s0, s4, sd, sp⟩ := real_root (q := 1 * 4⁻¹) 4 hu.self_of_nhds (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v ^ 2) ^ (1 * 4⁻¹ : ℝ))
      (b * (2 * t) * (1 * 4⁻¹) * (a + b * t ^ 2) ^ (1 * 4⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul b).const_add a).rpow_const (p := 1 * 4⁻¹) (.inl hu.self_of_nhds.ne')
    simpa using h
  have e1 : 1 + -1 * (a + b * t ^ 2) * a⁻¹ = -1 * b * t ^ 2 * a⁻¹ := by field_simp; ring
  have e2 : b * c + -1 * a * d + d * (a + b * t ^ 2) = b * (c + d * t ^ 2) := by ring
  refine ⟨_, _, 2 * √(|b| / |a|) * (|t| / t), dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|1 + -1 * w ^ 4 * a⁻¹| * (b * c + -1 * a * d + d * w ^ 4) := by fun_prop
    refine (hw.continuousAt.eventually_ne (y := 0) ?_).mono fun w h => ⟨ha, h⟩
    rw [s4, e1, e2, q]
    exact mul_ne_zero (mul_ne_zero B0 t1) (mul_ne_zero hb d0)
  · rw [s4, e1, e2, q, sd]
    generalize (a + b * t ^ 2) ^ (1 * 4⁻¹ : ℝ) = s at *
    rw [← s4]
    field_simp
    norm_num
  · filter_upwards [abs_near t0] with v ⟨v0, hv⟩ Φ
    refine ⟨⟨ha, v0⟩, ?_⟩
    rw [q, hv]
    field_simp

theorem rule32_corrected_v2fractional_real : CRule.HoldsFX rule32_corrected.heads rule32_corrected .real :=
  ⟨by simp [Supported, rule32_corrected.heads], fun E _ => ⟨excludedIsolated_x _ _, rule32_corrected_subst E⟩⟩

theorem rule34_corrected_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule34_corrected.conditions
      (away rule34_corrected.body rule34_corrected.excluded) rule34_corrected.result rule34_corrected.integrals
      rule34_corrected.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule34_corrected, rule34, away] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 3 4 (by decide) (by norm_num) (Laws.of_frac 3 4 (by decide) (by norm_num) hv.1.1)
  obtain ⟨ha, hb⟩ := hc
  have t0 : t ≠ 0 := hF.self_of_nhds.2
  have d0 : c + d * t ^ 2 ≠ 0 := right_ne_zero_of_mul hF.self_of_nhds.1.2
  have B0 : √(|b| / |a|) ≠ 0 := (Real.sqrt_pos.2 (div_pos (abs_pos.2 hb) (abs_pos.2 ha))).ne'
  have q : ∀ v : ℝ, √|-1 * b * v ^ 2 * a⁻¹| = √(|b| / |a|) * |v| := fun v => by
    rw [show |-1 * b * v ^ 2 * a⁻¹| = |b| / |a| * |v| ^ 2 by
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_pow]; simp only [abs_neg, abs_one, one_mul]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg v)]
  have t1 := abs_ne_zero.2 t0
  obtain ⟨s0, s4, sd, sp⟩ := real_root (q := 1 * 4⁻¹) 4 hu.self_of_nhds (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  refine ⟨_, _, √(|b| / |a|) * (|t| / t) * 2⁻¹, dy, .of_forall fun _ => trivial, fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|-1 * b * w * a⁻¹| := by fun_prop
    have hz : Continuous fun w : ℝ => a + b * w := by fun_prop
    have hd : Continuous fun w : ℝ => c + d * w := by fun_prop
    filter_upwards [hw.continuousAt.eventually_ne (y := 0) (by rw [q]; exact mul_ne_zero B0 t1),
      hz.continuousAt.eventually_const_lt hu.self_of_nhds, hd.continuousAt.eventually_ne (y := 0) d0] with w h1 h2 h3
    exact ⟨⟨ha, .inr (.inl h2)⟩, mul_ne_zero (mul_ne_zero h1 (Real.rpow_pos_of_pos h2 _).ne') h3⟩
  · rw [q]
    have := (Real.rpow_pos_of_pos hu.self_of_nhds (3 * 4⁻¹)).ne'
    field_simp
  · filter_upwards [abs_near t0] with v ⟨v0, hv⟩ Φ
    refine ⟨⟨ha, mul_ne_zero two_ne_zero v0⟩, ?_⟩
    rw [q, hv]
    field_simp

theorem rule34_corrected_v2fractional_real : CRule.HoldsFX rule34_corrected.heads rule34_corrected .real :=
  ⟨by simp [Supported, rule34_corrected.heads], fun E _ => ⟨excludedIsolated_x _ _, rule34_corrected_subst E⟩⟩

end OSR.Rubi.S1_1_2_3
