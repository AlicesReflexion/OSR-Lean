module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lp49LogSwapBoundary_sample (f : K) (s : String) : K := if s="f" then f else 1

end

end OSR.Toolkit
