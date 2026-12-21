module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- A zero of the radicand on the interior would have zero derivative.
For a moving phase this would force the excluded equality a² = b². -/
theorem csc_radicand_pos {a b e f t : ℝ}
    (hab : a^2 + -b^2 ≠ 0) (hg : f ≠ 0 ∨ a+b*Fn.csc e ≠ 0)
    (hs : Real.sin (e+f*t) ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*Fn.csc (e+f*x)) :
    0 < a+b*Fn.csc (e+f*t) := by
  apply lt_of_le_of_ne h.self_of_nhds
  intro hz
  by_cases hf : f = 0
  · obtain he := hg.resolve_left (not_not.mpr hf)
    subst f
    exact he (by simpa using hz.symm)
  · have hp := ((hasDerivAt_id t).const_mul f).const_add e
    have hd := (((hp.sin).inv hs).const_mul b).const_add a
    have hmin : IsLocalMin (fun x => a+b*(Real.sin (e+f*x))⁻¹) t := by
      change ∀ᶠ x in 𝓝 t, a+b*(Real.sin (e+f*t))⁻¹ ≤ a+b*(Real.sin (e+f*x))⁻¹
      have ht : a+b*(Real.sin (e+f*t))⁻¹ = 0 := by simpa [Fn.csc, one_div] using hz.symm
      simpa only [ht, Fn.csc, one_div] using h
    have hd0 := hmin.hasDerivAt_eq_zero hd
    have hzero : a*Real.sin (e+f*t)+b=0 := by
      simp [Fn.csc, one_div] at hz
      field_simp [hs] at hz
      linarith
    have circ := Real.sin_sq_add_cos_sq (e+f*t)
    field_simp [hs] at hd0
    simp only [id_eq] at hd0
    apply hab
    grobner

end

end OSR.Toolkit
