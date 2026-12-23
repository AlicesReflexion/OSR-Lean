module

public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!
# No antiderivative near a jump

The notes on branch cuts use this: where an integrand jumps across a cut, no formula for its
integral can
hold near a point of the cut, so leaving the cut out is necessary there. That a particular integrand
jumps
is checked separately.
-/

namespace OSR.Toolkit

open Filter Topology

/-- Over ℂ, a function that has an antiderivative near `t` is continuous at `t`. -/
theorem continuousAt_of_antiderivative {F f : ℂ → ℂ} {t : ℂ}
    (h : ∀ᶠ v in 𝓝 t, HasDerivAt F (f v) v) : ContinuousAt f t := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hD : DifferentiableOn ℂ F (Metric.ball t r) := fun v hv =>
    (hb v hv).differentiableAt.differentiableWithinAt
  have ha := (hD.analyticAt (Metric.ball_mem_nhds t hr)).deriv.continuousAt
  exact ha.congr (h.mono fun v hv => hv.deriv)

/-- Over ℂ, a function that is not continuous at `t` has no antiderivative near `t`. -/
theorem no_antiderivative_of_not_continuousAt {f : ℂ → ℂ} {t : ℂ} (h : ¬ContinuousAt f t) :
    ¬∃ F : ℂ → ℂ, ∀ᶠ v in 𝓝 t, HasDerivAt F (f v) v :=
  fun ⟨_, hF⟩ => h (continuousAt_of_antiderivative hF)

end OSR.Toolkit
