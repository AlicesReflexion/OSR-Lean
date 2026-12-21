module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.IntegrationFindings
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def lp53RefR2_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR2_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

end

end OSR.Toolkit
