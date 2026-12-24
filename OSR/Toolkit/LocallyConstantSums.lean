module

public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # A sum of a sine and a cosine is not constant near any point -/

namespace OSR.Toolkit

open OSR OSR.Calculus Filter Topology

/-- `b + a cos u + c sin u` with a linear `u` is not constant near any point, unless `a = c = 0`. -/
theorem varies_cosine_add_sine {E : Ext ℂ} {a b c d e t : ℂ} (h : a ≠ 0 ∨ c ≠ 0) (he : e ≠ 0) :
    Varies t fun v => b + a * (Interp.complex.withExt E).cos (d + e * v) +
      c * (Interp.complex.withExt E).sin (d + e * v) := by
  have hu : ∀ v, HasDerivAt (fun v : ℂ => d + e * v) e v := fun v => by
    simpa using ((hasDerivAt_id v).const_mul e).const_add d
  let g : ℂ → ℂ := fun v => e * (c * Complex.cos (d + e * v) - a * Complex.sin (d + e * v))
  have hf : ∀ v, HasDerivAt (fun v => b + a * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) (g v) v :=
    fun v => ((((hu v).ccos.const_mul a).const_add b).add ((hu v).csin.const_mul c)).congr_deriv (by simp only [g]; ring)
  have hg : HasDerivAt g (-(e ^ 2 * (a * Complex.cos (d + e * t) + c * Complex.sin (d + e * t)))) t :=
    ((((hu t).ccos.const_mul c).sub ((hu t).csin.const_mul a)).const_mul e).congr_deriv (by ring)
  refine ⟨g, ?_⟩
  suffices ∀ᶠ v in 𝓝[≠] t, g v ≠ 0 from this.mono fun v hv => ⟨hf v, hv⟩
  by_cases h0 : g t = 0
  · have h1 : -(e ^ 2 * (a * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))) ≠ 0 := by
      intro h1
      have h2 : a * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) = 0 := by simpa [he] using h1
      have h3 : c * Complex.cos (d + e * t) - a * Complex.sin (d + e * t) = 0 := by simpa [g, he] using h0
      have h4 := Complex.sin_sq_add_cos_sq (d + e * t)
      rcases h with h | h
      · exact h (by linear_combination Complex.cos (d + e * t) * h2 - Complex.sin (d + e * t) * h3 - a * h4)
      · exact h (by linear_combination Complex.sin (d + e * t) * h2 + Complex.cos (d + e * t) * h3 - c * h4)
    have := hg.eventually_ne h1 (c := 0)
    exact this
  · exact (hg.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds

end OSR.Toolkit
