module

public import OSR.Calculus
public import OSR.Rule

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec2_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec2_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec2_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec2_repo, locator := legacy, revision := some Helpers.integrationRec2_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Toolkit.Statements
