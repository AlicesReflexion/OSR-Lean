module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OSR.Calculus
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open Filter Topology

/-- Differentiate the two residuals of the square-root reduction without dividing by the scale. -/
theorem rootPartsKernel (R P Φ Ψ : ℝ→ℝ) (D L k n B t:ℝ)
    (hr:R t≠0) (sq:(R t)^2=1+L*t^2)
    (r:HasDerivAt R (L*t/R t) t) (p:HasDerivAt P (k*n*B/R t) t)
    (s1:HasDerivAt Φ (t*B) t) (s2:HasDerivAt Ψ (P t/R t) t) :
    HasDerivAt (fun z=> z*(D*R z)*P z/2-(k*n/2*D)*Φ z+(1/2*D)*Ψ z)
      (D*R t*P t) t := by
  have h := ((((hasDerivAt_id' t).mul (r.const_mul D)).mul p).div_const 2).sub (s1.const_mul (k*n/2*D))
  apply (h.add (s2.const_mul (1/2*D))).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hr]
  linear_combination -(D*P t)*sq

theorem lp51HyperRootKernel_scaleRoot (d L e : ℝ) (hd:0≤d) (ee:e=d*L) (z:ℝ) :
    Real.sqrt (d+e*z^2)=Real.sqrt d*Real.sqrt (1+L*z^2) := by
  rw [←Real.sqrt_mul hd,ee]
  congr 1
  ring

theorem lp51HyperRootKernel_radicalSlope (L t:ℝ) (pos:0<1+L*t^2) :
    HasDerivAt (fun z=>Real.sqrt (1+L*z^2)) (L*t/Real.sqrt (1+L*t^2)) t := by
  apply ((((hasDerivAt_pow 2 t).const_mul L).const_add 1).sqrt pos.ne').congr_deriv
  ring

end

end OSR.Toolkit
