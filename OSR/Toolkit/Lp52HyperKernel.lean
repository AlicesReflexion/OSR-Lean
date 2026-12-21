module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OSR.Calculus
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open Filter Topology

theorem lp52HyperKernel_scaleRoot (C d D L e :ℝ) (hD:0≤D) (q:d=D*C) (ee:e=D*L) (z:ℝ) :
    Real.sqrt (d+e*z^2)=Real.sqrt D*Real.sqrt (C+L*z^2) := by
  rw [←Real.sqrt_mul hD,q,ee];congr 1;ring

theorem lp52HyperKernel_radicalSlope (C L t:ℝ) (pos:0<C+L*t^2) :
    HasDerivAt (fun z=>Real.sqrt (C+L*z^2)) (L*t/Real.sqrt (C+L*t^2)) t := by
  apply ((((hasDerivAt_pow 2 t).const_mul L).const_add C).sqrt pos.ne').congr_deriv
  ring

/-- Differentiate the weighted square-root recursion; M1 encodes the raised monomial. -/
theorem weightedRootKernel (R P M1 Φ Ψ : ℝ→ℝ) (D L k n B f m W t:ℝ)
    (hr:R t≠0) (hf:f≠0) (hm:m+1≠0)
    (r:HasDerivAt R (L*t/R t) t) (p:HasDerivAt P (k*n*B/R t) t)
    (w:HasDerivAt M1 ((m+1)*W*f) t)
    (s1:HasDerivAt Φ (M1 t*B) t) (s2:HasDerivAt Ψ ((M1 t*(f*t))*P t/R t) t) :
    HasDerivAt (fun z=> M1 z*(D*R z)*P z/(f*(m+1))-
      (k*n/(f*(m+1))*D)*Φ z-(L/(f^2*(m+1))*D)*Ψ z) (W*(D*R t)*P t) t := by
  have E := (((w.mul (r.const_mul D)).mul p).div_const (f*(m+1))).sub (s1.const_mul (k*n/(f*(m+1))*D))
  apply (E.sub (s2.const_mul (L/(f^2*(m+1))*D))).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hr,hf,hm]
  ring

end

end OSR.Toolkit
