module

public import OSR.IntegrationFindings
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance

@[expose] public section
noncomputable section

/-! # Section 4.1.12: the record of the source of older rules -/

namespace OSR.Rubi.S4_1_12

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec100_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec100_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec100_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Rubi.S4_1_12
