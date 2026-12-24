module

public import OSR.Rubi.C1.S1_2_1_1.Stated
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

/-! # Section 1.2.1.1: substitutions with cube and fourth roots -/

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A quadratic polynomial without two real zeros is positive for `c > 0`, except at a double zero. -/
theorem pos_of_discriminant {a b c v : ℝ} (hw : b + 2 * c * v ≠ 0) (hc : 0 < c)
    (hd : 0 < 4 * a * c + -1 * b ^ 2 ∨ 4 * a * c + -1 * b ^ 2 = 0) : 0 < a + b * v + c * v ^ 2 := by
  have h1 : 0 < (b + 2 * c * v) ^ 2 := by positivity
  have h2 : 0 ≤ 4 * a * c + -1 * b ^ 2 := hd.elim le_of_lt fun h => h.ge
  have h3 : 0 < 4 * c * (a + b * v + c * v ^ 2) := by nlinarith
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h3

/-- The zero of `b + 2 c x` is an isolated point, unless `b = c = 0`. -/
theorem slope_isolated (E : Ext ℝ) {cs : List Cond} {F : Expr}
    (hc : ∀ env, Conds (Interp.real.withExt E) (PowerExt.realWith E) env cs → env "b" ≠ 0 ∨ env "c" ≠ 0) :
    ExcludedIsolatedF (Interp.real.withExt E) (PowerExt.realWith E) "x" cs F [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))] := by
  intro env h t _ e he
  obtain rfl := List.mem_singleton.1 he
  have h0 := hc env ((Laws.realWith E).conds h)
  have hs : ∀ v : ℝ, evalF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
      (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) = env "b" + 2 * env "c" * v := fun v => by simp [evalF]
  simp only [hs]
  refine Filter.Eventually.mono ?_ fun v hv => ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩, hv⟩
  have hw : Continuous fun v : ℝ => env "b" + 2 * env "c" * v := by fun_prop
  by_cases h1 : env "b" + 2 * env "c" * t = 0
  · refine eventually_nhdsWithin_of_forall fun v hv h2 => hv ?_
    have c0 : env "c" ≠ 0 := fun c0 => by simp [c0] at h0 h1; exact h0 h1
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero c0) (by linear_combination h2 - h1)
  · exact nhdsWithin_le_nhds (hw.continuousAt.eventually_ne h1)

theorem rule22_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule22.conditions
      (away rule22.body [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]) rule22.result rule22.integrals rule22.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule22, away] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2, -⟩ := hc
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := hF.mono fun v hv => hv.1.elim id fun h =>
    pos_of_discriminant hv.2 (h1.resolve_left fun h0 => h0 h.2) ((or_assoc.1 h2).resolve_left fun h0 => h0 h.2)
  have ut := hu.self_of_nhds
  have w0 : b + 2 * c * t ≠ 0 := hF.self_of_nhds.2
  obtain ⟨s0, sn, sd, -⟩ := real_root (q := 1 * 4⁻¹) 4 ut (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v + c * v ^ 2) ^ (1 * 4⁻¹ : ℝ))
      ((b + 2 * c * t) * (1 * 4⁻¹) * (a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_id t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)
    refine (HasDerivAt.rpow_const (p := 1 * 4⁻¹) h (.inl ut.ne')).congr_deriv ?_
    simp only [id, Pi.add_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have r : b ^ 2 + -1 * 4 * a * c + 4 * c * ((a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ : ℝ)) ^ 4 = (b + 2 * c * t) ^ 2 := by
    rw [sn]; ring
  have e : (4 : ℝ) * (p + 1) + -1 * 1 = 4 * p + (3 : ℕ) := by push_cast; ring
  have hw : Continuous fun v : ℝ => b + 2 * c * v := by fun_prop
  refine ⟨_, _, 4 * (|b + 2 * c * t| / (b + 2 * c * t)), dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hz : Continuous fun w : ℝ => b ^ 2 + -1 * 4 * a * c + 4 * c * w ^ 4 := by fun_prop
    have h0 : 0 < b ^ 2 + -1 * 4 * a * c + 4 * c * ((a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ : ℝ)) ^ 4 := by rw [r]; positivity
    filter_upwards [hz.continuousAt.eventually_const_lt h0, eventually_gt_nhds s0] with w h1 h2
    exact ⟨.inr (.inl h2), h1.le, (Real.sqrt_pos.2 h1).ne'⟩
  · rw [r, sd, e, Real.rpow_add s0, Real.rpow_natCast, Real.sqrt_sq_eq_abs,
      show (a + b * t + c * t ^ 2) ^ p = ((a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ : ℝ)) ^ (4 * p) by
        rw [← Real.rpow_mul ut.le]; congr 1; ring]
    generalize (a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ : ℝ) = s at *
    have h1 := abs_ne_zero.2 w0
    rw [← sn]
    generalize |b + 2 * c * t| = W at *
    generalize b + 2 * c * t = w at *
    generalize s ^ (4 * p) = S
    field_simp
  · filter_upwards [hw.continuousAt.eventually (abs_near w0)] with v ⟨v0, hv⟩ Φ
    refine ⟨⟨sq_nonneg _, v0⟩, ?_⟩
    rw [Real.sqrt_sq_eq_abs, hv]
    field_simp

theorem rule23_subst (E : Ext ℝ) :
    AntiderivSubstHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule23.conditions
      (away rule23.body [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]) rule23.result rule23.integrals rule23.substs := by
  refine (Laws.realWith E).subst_near fun env hc t hF => ?_
  simp only [rule23, away] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2, -⟩ := hc
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := hF.mono fun v hv => hv.1.elim id fun h =>
    pos_of_discriminant hv.2 (h1.resolve_left fun h0 => h0 h.2) ((or_assoc.1 h2).resolve_left fun h0 => h0 h.2)
  have ut := hu.self_of_nhds
  have w0 : b + 2 * c * t ≠ 0 := hF.self_of_nhds.2
  obtain ⟨s0, sn, sd, -⟩ := real_root (q := 1 * 3⁻¹) 3 ut (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v + c * v ^ 2) ^ (1 * 3⁻¹ : ℝ))
      ((b + 2 * c * t) * (1 * 3⁻¹) * (a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_id t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)
    refine (HasDerivAt.rpow_const (p := 1 * 3⁻¹) h (.inl ut.ne')).congr_deriv ?_
    simp only [id, Pi.add_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have r : b ^ 2 + -1 * 4 * a * c + 4 * c * ((a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ)) ^ 3 = (b + 2 * c * t) ^ 2 := by
    rw [sn]; ring
  have e : (3 : ℝ) * (p + 1) + -1 * 1 = 3 * p + (2 : ℕ) := by push_cast; ring
  have hw : Continuous fun v : ℝ => b + 2 * c * v := by fun_prop
  refine ⟨_, _, 3 * (|b + 2 * c * t| / (b + 2 * c * t)), dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hz : Continuous fun w : ℝ => b ^ 2 + -1 * 4 * a * c + 4 * c * w ^ 3 := by fun_prop
    have h0 : 0 < b ^ 2 + -1 * 4 * a * c + 4 * c * ((a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ)) ^ 3 := by rw [r]; positivity
    filter_upwards [hz.continuousAt.eventually_const_lt h0, eventually_gt_nhds s0] with w h1 h2
    exact ⟨.inr (.inl h2), h1.le, (Real.sqrt_pos.2 h1).ne'⟩
  · rw [r, sd, e, Real.rpow_add s0, Real.rpow_natCast, Real.sqrt_sq_eq_abs,
      show (a + b * t + c * t ^ 2) ^ p = ((a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ)) ^ (3 * p) by
        rw [← Real.rpow_mul ut.le]; congr 1; ring]
    generalize (a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = s at *
    have h1 := abs_ne_zero.2 w0
    rw [← sn]
    generalize |b + 2 * c * t| = W at *
    generalize b + 2 * c * t = w at *
    generalize s ^ (3 * p) = S
    field_simp
  · filter_upwards [hw.continuousAt.eventually (abs_near w0)] with v ⟨v0, hv⟩ Φ
    refine ⟨⟨sq_nonneg _, v0⟩, ?_⟩
    rw [Real.sqrt_sq_eq_abs, hv]
    field_simp

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => ⟨slope_isolated E fun env h => by simpa [rule22, Conds, CondVal, Dom, val] using h.2.2, rule22_subst E⟩⟩

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ => ⟨slope_isolated E fun env h => by simpa [rule23, Conds, CondVal, Dom, val] using h.2.2, rule23_subst E⟩⟩

end OSR.Rubi.S1_2_1_1
