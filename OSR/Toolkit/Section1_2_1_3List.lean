module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_sq (t : 𝕜) : HasDerivAt (fun v => v ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

end

end OSR.Toolkit
