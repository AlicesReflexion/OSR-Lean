module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-!
# A radicand that is a constant times a square

`NearLaws.radicand` needs a zero at which the radicand has a nonzero derivative. Where the radicand
is `c w ^ 2` and `w` has a simple zero, its square root is over `ℂ` still not defined near the zero,
since `c w ^ 2` takes negative real values there (`complex_square_radicand`). Over `ℝ` it is, for
positive `c`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem complex_square_radicand {c t w' : ℂ} {w : ℂ → ℂ} (hc : c ≠ 0)
    (hw : HasStrictDerivAt w w' t) (hw' : w' ≠ 0)
    (hd : ∀ᶠ y in 𝓝 t, Interp.complex.rootDefined (c * w y ^ 2) 2) : w t ≠ 0 := by
  intro h0
  have hz : ∀ᶠ z in 𝓝 (0 : ℂ), c * z ^ 2 ∈ Complex.slitPlane ∨ c * z ^ 2 = 0 := by
    have h1 := hw.map_nhds_eq hw'
    rw [h0] at h1
    rw [← h1]
    exact Filter.eventually_map.2 (hd.mono fun y hy => hy.2)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-c⁻¹) (n := 2) two_pos
  have hs' : c * s ^ 2 = -1 := by rw [hs]; field_simp
  have hl : Tendsto (fun r : ℝ => (r : ℂ) * s) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun r : ℝ => (r : ℂ) * s := by fun_prop
    exact (h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := ((hl.eventually hz).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have e1 : c * ((r : ℂ) * s) ^ 2 = ((-r ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (r : ℂ) ^ 2 * hs'
  rw [e1] at hr
  rcases hr with hr | hr
  · rw [Complex.ofReal_mem_slitPlane] at hr
    nlinarith
  · have : -r ^ 2 = 0 := by exact_mod_cast hr
    nlinarith

end OSR.Toolkit
