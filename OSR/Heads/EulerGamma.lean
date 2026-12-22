module

public import OSR.HeadSemantics
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

/-!
# `EulerGamma`

Euler's constant `γ = lim (1 + 1/2 + … + 1/n - log n) = 0.5772…`, applied to no arguments: Mathlib's
`Real.eulerMascheroniConstant`.

Convention: Mathematica's `EulerGamma` (reference.wolfram.com/language/ref/EulerGamma.html).
-/

namespace OSR.Heads

/-- RUBI's `EulerGamma`, the symbol `nums1#gamma` of OpenMath. -/
noncomputable def eulerGamma : HeadSem where
  sym := ⟨"nums1", "gamma"⟩
  real := some (.point (fun _ => Real.eulerMascheroniConstant) (fun xs => xs = []))
  complex := some (.point (fun _ => (Real.eulerMascheroniConstant : ℂ)) (fun xs => xs = []))

end OSR.Heads
