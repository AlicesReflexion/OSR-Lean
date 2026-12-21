module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp37TrigSineChart
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37TrigSineChart_readTwo _root_.OSR.Toolkit.lp37TrigSineChart_readNegOne
open OSR OSR.Calculus Filter Topology

noncomputable def lp37TrigSineChart_phase (env : String → ℝ) (w : ℝ) := env "e" + env "f"*w

end

end OSR.Toolkit
