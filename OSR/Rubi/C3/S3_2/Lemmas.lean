module

public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance

@[expose] public section
noncomputable section

/-! # Rubi section 3.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec98_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec98_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Rubi.S3_2
