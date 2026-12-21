module

public import OSR.Calculus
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

def Helpers.integrationRec107_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec107_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

end

end OSR.Toolkit
