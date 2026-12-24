module

public import OSR.Rubi.C1.S1_1_2_1.Stated
public import OSR.Rubi.C1.S1_1_2_1.StatedCubeRoots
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

/-! # Section 1.1.2.1: substitutions with a cube or fourth root, with absolute values -/

namespace OSR.Rubi.S1_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common

theorem rule27_corrected_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule27_corrected.conditions
      (away rule27_corrected.body rule27_corrected.excluded) rule27_corrected.result rule27_corrected.integrals
      rule27_corrected.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule27_corrected, rule27, away] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 1 3 (by decide) (by norm_num) (Laws.of_frac 1 3 (by decide) (by norm_num) hv.1.1)
  have t0 : t ≠ 0 := hF.self_of_nhds.2
  obtain ⟨s0, s3, sd, sp⟩ := real_root (q := 1 * 3⁻¹) 3 hu.self_of_nhds (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v ^ 2) ^ (1 * 3⁻¹ : ℝ))
      (b * (2 * t) * (1 * 3⁻¹) * (a + b * t ^ 2) ^ (1 * 3⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul b).const_add a).rpow_const (p := 1 * 3⁻¹) (.inl hu.self_of_nhds.ne')
    simpa using h
  have q : ∀ v : ℝ, √|b * v ^ 2| = √|b| * |v| := fun v => by
    rw [abs_mul, Real.sqrt_mul (abs_nonneg b), abs_pow, Real.sqrt_sq (abs_nonneg v)]
  have b0 : √|b| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hc)).ne'
  have e : ∀ w : ℝ, w ^ 3 = a + b * t ^ 2 → -1 * a + w ^ 3 = b * t ^ 2 := fun w h => by rw [h]; ring
  refine ⟨_, _, 3 * √|b| * (|t| / t) * (2 * b)⁻¹, dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|-1 * a + w ^ 3| := by fun_prop
    refine hw.continuousAt.eventually_ne ?_
    rw [e _ s3, q]
    exact mul_ne_zero b0 (abs_ne_zero.2 t0)
  · rw [e _ s3, q, sd]
    
    generalize (a + b * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = s at *
    have := abs_ne_zero.2 t0
    rw [← s3]
    field_simp
  · filter_upwards [abs_near t0] with v ⟨v0, hv⟩ Φ
    refine ⟨mul_ne_zero (mul_ne_zero two_ne_zero hc) v0, ?_⟩
    rw [q, hv]
    field_simp

theorem rule27_corrected_v2fractional_real : CRule.HoldsFX rule27_corrected.heads rule27_corrected .real :=
  ⟨by simp [Supported, rule27_corrected.heads], fun E _ => ⟨excludedIsolated_x _ _, rule27_corrected_subst E⟩⟩

theorem rule28_corrected_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule28_corrected.conditions
      (away rule28_corrected.body rule28_corrected.excluded) rule28_corrected.result rule28_corrected.integrals
      rule28_corrected.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule28_corrected, rule28, away] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 2 3 (by decide) (by norm_num) (Laws.of_frac 2 3 (by decide) (by norm_num) hv.1.1)
  have t0 : t ≠ 0 := hF.self_of_nhds.2
  obtain ⟨s0, s3, sd, sp⟩ := real_root (q := 1 * 3⁻¹) 3 hu.self_of_nhds (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v ^ 2) ^ (1 * 3⁻¹ : ℝ))
      (b * (2 * t) * (1 * 3⁻¹) * (a + b * t ^ 2) ^ (1 * 3⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul b).const_add a).rpow_const (p := 1 * 3⁻¹) (.inl hu.self_of_nhds.ne')
    simpa using h
  have q : ∀ v : ℝ, √|b * v ^ 2| = √|b| * |v| := fun v => by
    rw [abs_mul, Real.sqrt_mul (abs_nonneg b), abs_pow, Real.sqrt_sq (abs_nonneg v)]
  have b0 : √|b| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hc)).ne'
  have e : ∀ w : ℝ, w ^ 3 = a + b * t ^ 2 → -1 * a + w ^ 3 = b * t ^ 2 := fun w h => by rw [h]; ring
  refine ⟨_, _, 3 * √|b| * (|t| / t) * (2 * b)⁻¹, dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|-1 * a + w ^ 3| := by fun_prop
    refine hw.continuousAt.eventually_ne ?_
    rw [e _ s3, q]
    exact mul_ne_zero b0 (abs_ne_zero.2 t0)
  · rw [e _ s3, q, sd]
    rw [sp 2 (2 * 3⁻¹) (by norm_num)]
    generalize (a + b * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = s at *
    have := abs_ne_zero.2 t0
    rw [← s3]
    field_simp
  · filter_upwards [abs_near t0] with v ⟨v0, hv⟩ Φ
    refine ⟨mul_ne_zero (mul_ne_zero two_ne_zero hc) v0, ?_⟩
    rw [q, hv]
    field_simp

theorem rule28_corrected_v2fractional_real : CRule.HoldsFX rule28_corrected.heads rule28_corrected .real :=
  ⟨by simp [Supported, rule28_corrected.heads], fun E _ => ⟨excludedIsolated_x _ _, rule28_corrected_subst E⟩⟩

theorem rule8_corrected_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule8_corrected.conditions
      rule8_corrected.body rule8_corrected.result rule8_corrected.integrals
      rule8_corrected.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule8_corrected, rule8] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 7 6 (by decide) (by norm_num) (Laws.of_frac 7 6 (by decide) (by norm_num) hv.1)
  have a1 := abs_pos.2 hc
  obtain ⟨α0, α3, -, αp⟩ := real_root (q := 1 * 3⁻¹) 3 a1 (by norm_num)
  have dy := deriv_quotient_sqrt (hu.self_of_nhds)
  have r : ∀ v, 0 < a + b * v ^ 2 → 1 + -1 * b * (v * (√(a + b * v ^ 2))⁻¹) ^ 2 = a * (a + b * v ^ 2)⁻¹ := fun v hv => by
    have := Real.sq_sqrt hv.le
    have h0 := (Real.sqrt_pos.2 hv).ne'
    rw [mul_pow, inv_pow, this]; field_simp; ring
  have p1 : ∀ v, 0 < a + b * v ^ 2 → 0 < |a * (a + b * v ^ 2)⁻¹| := fun v hv =>
    abs_pos.2 (mul_ne_zero hc (inv_ne_zero hv.ne'))
  have k : ∀ v, 0 < a + b * v ^ 2 → ∀ p : ℝ, |a * (a + b * v ^ 2)⁻¹| ^ p = |a| ^ p / (a + b * v ^ 2) ^ p := fun v hv p => by
    rw [abs_mul, abs_inv, abs_of_pos hv, ← div_eq_mul_inv, Real.div_rpow a1.le hv.le]
  refine ⟨_, _, a * |a|⁻¹ * (|a| ^ (2 * 3⁻¹ : ℝ))⁻¹, dy, hu.mono fun v hv => ⟨hv.le, (Real.sqrt_pos.2 hv).ne'⟩, fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => |1 + -1 * b * w ^ 2| := by fun_prop
    have h0 := p1 t hu.self_of_nhds
    rw [← r t hu.self_of_nhds] at h0
    filter_upwards [hw.continuousAt.eventually_const_lt h0] with w hw
    exact ⟨.inr (.inl hw), (Real.rpow_pos_of_pos hw _).ne'⟩
  · obtain ⟨s0, s6, -, sp⟩ := real_root (q := 1 * 6⁻¹) 6 hu.self_of_nhds (by norm_num)
    have s3 : √(a + b * t ^ 2) = ((a + b * t ^ 2) ^ (1 * 6⁻¹ : ℝ)) ^ 3 := by
      rw [← sp 3 (1 / 2) (by norm_num), Real.sqrt_eq_rpow]
    rw [r t hu.self_of_nhds, k t hu.self_of_nhds, sp 7 (7 * 6⁻¹) (by norm_num), sp 2 (1 * 3⁻¹) (by norm_num), s3, αp 2 (2 * 3⁻¹) (by norm_num)]
    generalize (a + b * t ^ 2) ^ (1 * 6⁻¹ : ℝ) = s at *
    generalize |a| ^ (1 * 3⁻¹ : ℝ) = α at *
    have sg : a * |a|⁻¹ * a = α ^ 3 := by rw [α3]; field_simp; exact (sq_abs a).symm
    rw [show a * |a|⁻¹ = α ^ 3 / a from (eq_div_iff hc).2 sg]
    field_simp
  · filter_upwards [hu] with v hv Φ
    have h1 := (Real.rpow_pos_of_pos hv (2 * 3⁻¹)).ne'
    have h2 := (Real.rpow_pos_of_pos (p1 v hv) (2 * 3⁻¹)).ne'
    have h3 := (Real.rpow_pos_of_pos a1 (2 * 3⁻¹)).ne'
    refine ⟨⟨a1.ne', ⟨.inr (.inl hv), hv.ne', .inr (.inl (p1 v hv))⟩, mul_ne_zero h1 h2⟩, ?_⟩
    rw [k v hv] at h2 ⊢
    field_simp

theorem rule8_corrected_v2fractional_real : CRule.HoldsFX rule8_corrected.heads rule8_corrected .real :=
  ⟨by simp [Supported, rule8_corrected.heads], fun E _ => rule8_corrected_subst E⟩

theorem rule30_corrected_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule30_corrected.conditions
      rule30_corrected.body rule30_corrected.result rule30_corrected.integrals
      rule30_corrected.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule30_corrected, rule30] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 5 6 (by decide) (by norm_num) (Laws.of_frac 5 6 (by decide) (by norm_num) hv.1)
  have a1 := abs_pos.2 hc
  obtain ⟨α0, α3, -, αp⟩ := real_root (q := 1 * 3⁻¹) 3 a1 (by norm_num)
  have dy := deriv_quotient_sqrt (hu.self_of_nhds)
  have r : ∀ v, 0 < a + b * v ^ 2 → 1 + -1 * b * (v * (√(a + b * v ^ 2))⁻¹) ^ 2 = a * (a + b * v ^ 2)⁻¹ := fun v hv => by
    have := Real.sq_sqrt hv.le
    have h0 := (Real.sqrt_pos.2 hv).ne'
    rw [mul_pow, inv_pow, this]; field_simp; ring
  have p1 : ∀ v, 0 < a + b * v ^ 2 → 0 < |a * (a + b * v ^ 2)⁻¹| := fun v hv =>
    abs_pos.2 (mul_ne_zero hc (inv_ne_zero hv.ne'))
  have k : ∀ v, 0 < a + b * v ^ 2 → ∀ p : ℝ, |a * (a + b * v ^ 2)⁻¹| ^ p = |a| ^ p / (a + b * v ^ 2) ^ p := fun v hv p => by
    rw [abs_mul, abs_inv, abs_of_pos hv, ← div_eq_mul_inv, Real.div_rpow a1.le hv.le]
  refine ⟨_, _, a * |a|⁻¹ * (|a| ^ (1 * 3⁻¹ : ℝ))⁻¹, dy, hu.mono fun v hv => ⟨hv.le, (Real.sqrt_pos.2 hv).ne'⟩, fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => |1 + -1 * b * w ^ 2| := by fun_prop
    have h0 := p1 t hu.self_of_nhds
    rw [← r t hu.self_of_nhds] at h0
    filter_upwards [hw.continuousAt.eventually_const_lt h0] with w hw
    exact ⟨.inr (.inl hw), (Real.rpow_pos_of_pos hw _).ne'⟩
  · obtain ⟨s0, s6, -, sp⟩ := real_root (q := 1 * 6⁻¹) 6 hu.self_of_nhds (by norm_num)
    have s3 : √(a + b * t ^ 2) = ((a + b * t ^ 2) ^ (1 * 6⁻¹ : ℝ)) ^ 3 := by
      rw [← sp 3 (1 / 2) (by norm_num), Real.sqrt_eq_rpow]
    rw [r t hu.self_of_nhds, k t hu.self_of_nhds, sp 5 (5 * 6⁻¹) (by norm_num), sp 4 (2 * 3⁻¹) (by norm_num), s3, αp 2 (2 * 3⁻¹) (by norm_num)]
    generalize (a + b * t ^ 2) ^ (1 * 6⁻¹ : ℝ) = s at *
    generalize |a| ^ (1 * 3⁻¹ : ℝ) = α at *
    have sg : a * |a|⁻¹ * a = α ^ 3 := by rw [α3]; field_simp; exact (sq_abs a).symm
    rw [show a * |a|⁻¹ = α ^ 3 / a from (eq_div_iff hc).2 sg]
    field_simp
  · filter_upwards [hu] with v hv Φ
    have h1 := (Real.rpow_pos_of_pos hv (1 * 3⁻¹)).ne'
    have h2 := (Real.rpow_pos_of_pos (p1 v hv) (1 * 3⁻¹)).ne'
    have h3 := (Real.rpow_pos_of_pos a1 (1 * 3⁻¹)).ne'
    refine ⟨⟨a1.ne', ⟨⟨hv.ne', .inr (.inl (p1 v hv))⟩, .inr (.inl hv)⟩, mul_ne_zero h2 h1⟩, ?_⟩
    rw [k v hv] at h2 ⊢
    field_simp

theorem rule30_corrected_v2fractional_real : CRule.HoldsFX rule30_corrected.heads rule30_corrected .real :=
  ⟨by simp [Supported, rule30_corrected.heads], fun E _ => rule30_corrected_subst E⟩

end OSR.Rubi.S1_1_2_1
