module

public import OSR.Rubi.C1.S1_1_3_3.Stated
public import OSR.Rubi.C1.S1_1_3_3.StatedCubeRoots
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

/-! # Section 1.1.3.3: substitutions with a cube or fourth root, with absolute values -/

namespace OSR.Rubi.S1_1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common

theorem rule39_corrected_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule39_corrected.conditions
      rule39_corrected.body rule39_corrected.result rule39_corrected.integrals
      rule39_corrected.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule39_corrected, rule39] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 4 := hF.mono fun v hv =>
    real_base_pos 1 4 (by decide) (by norm_num) (Laws.of_frac 1 4 (by decide) (by norm_num) hv.1)
  have d0 : c + d * t ^ 4 ≠ 0 := hF.self_of_nhds.2
  have A0 : √|a| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hc)).ne'
  have ut := hu.self_of_nhds
  obtain ⟨s0, s4, sd, sp⟩ := real_root (q := 1 * 4⁻¹) 4 ut (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => v * ((a + b * v ^ 4) ^ (1 * 4⁻¹ : ℝ))⁻¹)
      (a * ((a + b * t ^ 4) ^ (1 * 4⁻¹ : ℝ) * (a + b * t ^ 4))⁻¹) t := by
    have h := (((hasDerivAt_pow 4 t).const_mul b).const_add a).rpow_const (p := 1 * 4⁻¹) (.inl ut.ne')
    refine ((hasDerivAt_id t).mul (h.inv s0.ne')).congr_deriv ?_
    simp only [id, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, sd]
    generalize (a + b * t ^ 4) ^ (1 * 4⁻¹ : ℝ) = s at *
    rw [← s4]
    field_simp
    linear_combination s4
  have r : 1 + -1 * b * (t * ((a + b * t ^ 4) ^ (1 * 4⁻¹ : ℝ))⁻¹) ^ 4 = a * (a + b * t ^ 4)⁻¹ := by
    rw [mul_pow, inv_pow, s4]; field_simp; ring
  have r' : c + -1 * (b * c + -1 * a * d) * (t * ((a + b * t ^ 4) ^ (1 * 4⁻¹ : ℝ))⁻¹) ^ 4 =
      a * (c + d * t ^ 4) * (a + b * t ^ 4)⁻¹ := by
    rw [mul_pow, inv_pow, s4]; field_simp; ring
  have k : ∀ v, 0 < a + b * v ^ 4 → √|a * (a + b * v ^ 4)⁻¹| = √|a| / √(a + b * v ^ 4) := fun v hv => by
    rw [abs_mul, abs_inv, abs_of_pos hv, ← div_eq_mul_inv, Real.sqrt_div (abs_nonneg a)]
  refine ⟨_, _, √|a|, dy, hu.mono fun v hv => ⟨.inr (.inl hv), (Real.rpow_pos_of_pos hv _).ne'⟩, fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|1 + -1 * b * w ^ 4| * (c + -1 * (b * c + -1 * a * d) * w ^ 4) := by fun_prop
    refine hw.continuousAt.eventually_ne ?_
    rw [r, r', k t ut]
    exact mul_ne_zero (div_ne_zero A0 (Real.sqrt_pos.2 ut).ne') (mul_ne_zero (mul_ne_zero hc d0) (inv_ne_zero ut.ne'))
  · rw [r, r', k t ut]
    have s2 : √(a + b * t ^ 4) = ((a + b * t ^ 4) ^ (1 * 4⁻¹ : ℝ)) ^ 2 := by
      rw [← sp 2 (1 / 2) (by norm_num), Real.sqrt_eq_rpow]
    rw [s2]
    generalize (a + b * t ^ 4) ^ (1 * 4⁻¹ : ℝ) = s at *
    rw [← s4]
    field_simp
  · filter_upwards [hu] with v hv Φ
    have := (Real.sqrt_pos.2 hv).ne'
    refine ⟨⟨hv.le, hv.ne'⟩, ?_⟩
    rw [k v hv]
    field_simp

theorem rule39_corrected_v2fractional_real : CRule.HoldsFX rule39_corrected.heads rule39_corrected .real :=
  ⟨by simp [Supported, rule39_corrected.heads], fun E _ => rule39_corrected_subst E⟩

end OSR.Rubi.S1_1_3_3
