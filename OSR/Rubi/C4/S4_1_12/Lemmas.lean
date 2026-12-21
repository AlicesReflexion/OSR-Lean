module

public import OSR.IntegrationFindings
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec100
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: lemmas (core v2 layout, docs/core-v2.md) -/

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
