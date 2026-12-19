module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance

@[expose] public section

/-! # Shared definitions of the mechanically stated RUBI rules

Provenance helpers for `OSR/Rubi/Stated/Section*.lean`, written by
`scripts/state_rubi_rules.py`. -/

namespace OSR.Rubi.Stated.Common

open OSR OSR.Calculus

export OSR.IntegrationNum1.Helpers (migrated)

/-- The OpenSymbolicRules/Integration commit the vendored rule lists come from. -/
def listRev : String := "cdbe5b767c3c3eb44bd3e1ad1c7499007406ead5"

/-- Provenance of a rule of the list numbered by the conversion (a rule later
than Rubi 4.16.1). -/
def migratedList (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := OSR.IntegrationNum1.Helpers.repo, locator := legacy, revision := some listRev,
        license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.17.3.0", license := some "MIT" }] }

/-- Provenance of a rule of the Rubi 4.17.3.0 release. -/
def release (rubi : String) : Provenance :=
  { method := .derived,
    sources := [{ name := "Rubi", locator := rubi, revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end OSR.Rubi.Stated.Common
