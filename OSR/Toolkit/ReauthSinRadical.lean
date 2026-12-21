module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import OSR.IntegrationNum1.Provenance
public import OSR.RecLin
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- A zero of the radicand on the interior would have zero derivative.
For a moving phase this would force the excluded equality a² = b². -/
theorem sin_radicand_pos {a b e f t : ℝ}
    (hab : a^2 + -b^2 ≠ 0) (hg : f ≠ 0 ∨ a+b*Real.sin e ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*Real.sin (e+f*x)) :
    0 < a+b*Real.sin (e+f*t) := by
  apply lt_of_le_of_ne h.self_of_nhds
  intro hz
  by_cases hf : f = 0
  · obtain he := hg.resolve_left (not_not.mpr hf)
    subst f
    exact he (by simpa using hz.symm)
  · have hp := ((hasDerivAt_id t).const_mul f).const_add e
    have hd := (hp.sin.const_mul b).const_add a
    have hmin : IsLocalMin (fun x => a+b*Real.sin (e+f*x)) t := by
      change ∀ᶠ x in 𝓝 t, a+b*Real.sin (e+f*t) ≤ a+b*Real.sin (e+f*x)
      simpa only [hz.symm] using h
    have hd0 := hmin.hasDerivAt_eq_zero hd
    simp only [id_eq, mul_one] at hd0
    have circ := Real.sin_sq_add_cos_sq (e+f*t)
    apply hab
    grobner

end

end OSR.Toolkit
