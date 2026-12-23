module

public import OSR.Toolkit.MathlibImports
public import OSR.HeadSemantics

@[expose] public section
noncomputable section

/-! The inverse hyperbolic tangent over `ℝ` as a difference of logarithms. -/

namespace OSR.Rubi.S7_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- What the rules with `arctanh` use about it, for ℝ and ℂ. -/
theorem arctanh_real (E : Ext ℝ) (u : ℝ) (h : (Interp.real.withExt E).fnDefined .arctanh u) :
    (Interp.real.withExt E).fn .arctanh u = (Real.log (1 + u) - Real.log (1 - u)) / 2 := by
  have h : -1 < u ∧ u < 1 := h
  change Real.artanh u = _
  rw [Real.artanh_eq_half_log ⟨h.1.le, h.2.le⟩, Real.log_div (by linarith) (by linarith)]
  ring

end

end OSR.Rubi.S7_3_2
