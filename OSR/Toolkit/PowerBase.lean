module

public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # The base of a power with a nonconstant exponent

Where `F ^ (c (a + b x))` is defined near a point, for `c b ≠ 0`, the exponent takes values that are
not integers, so `F` is where the logarithm is defined; and `ln F = 0` only for `F = 1`. -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower Filter Topology

/-- A nonconstant linear term is not integer-valued near a point. -/
theorem not_eventually_int_linear {𝕜 : Type} [RCLike 𝕜] {a b c t : 𝕜} (hc : c ≠ 0) (hb : b ≠ 0) :
    ¬ ∀ᶠ v in 𝓝 t, ∃ k : ℤ, c * (a + b * v) = k := by
  intro h
  have hd : HasDerivAt (fun v => c * (a + b * v)) (c * b) t := by
    simpa using (((hasDerivAt_id t).const_mul b).const_add a).const_mul c
  have hn := hd.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨k, hk⟩ := h.self_of_nhds
  refine mul_ne_zero hc hb (hd.unique ((hasDerivAt_const t (k : 𝕜)).congr_of_eventuallyEq ?_))
  filter_upwards [h, hn] with w ⟨j, hj⟩ hw
  simp only [hj, hk, Metric.mem_ball, dist_eq_norm] at hw ⊢
  rw [← Int.cast_sub, ← RCLike.ofReal_intCast, RCLike.norm_ofReal] at hw
  have : |j - k| < 1 := by exact_mod_cast hw
  rw [Int.abs_lt_one_iff, sub_eq_zero] at this
  rw [this]

/-- The logarithm of a base `F ≠ 1` of a power with a nonconstant linear exponent is defined and
not 0. -/
def BaseLog {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ {F a b c t : 𝕜}, c ≠ 0 → b ≠ 0 → F ≠ 1 → (∀ᶠ v in 𝓝 t, P.powDefined F (c * (a + b * v))) →
    I.lnDefined F ∧ I.ln F ≠ 0

theorem BaseLog.realWith (E : Ext ℝ) : BaseLog (Interp.real.withExt E) (PowerExt.realWith E) := by
  intro F a b c t hc hb h1 h
  by_cases hF : 0 < F
  · exact ⟨by simpa [Interp.withExt, Interp.real] using hF, by
      simpa [Interp.withExt, Interp.real] using Real.log_ne_zero_of_pos_of_ne_one hF h1⟩
  · exact absurd (h.mono fun v hv => (hv.resolve_left hF).2) (not_eventually_int_linear hc hb)

theorem BaseLog.complexWith (E : Ext ℂ) :
    BaseLog (Interp.complex.withExt E) (PowerExt.complexWith E) := by
  intro F a b c t hc hb h1 h
  by_cases hF : F ∈ Complex.slitPlane
  · have hl : Complex.log F ≠ 0 := fun h0 => h1 (by
      rw [← Complex.exp_log (Complex.slitPlane_ne_zero hF), h0, Complex.exp_zero])
    exact ⟨by simpa [Interp.withExt, Interp.complex] using Complex.slitPlane_ne_zero hF, by
      simpa [Interp.withExt, Interp.complex] using hl⟩
  · exact absurd (h.mono fun v hv => (hv.resolve_left hF).2) (not_eventually_int_linear hc hb)

end OSR.Toolkit
