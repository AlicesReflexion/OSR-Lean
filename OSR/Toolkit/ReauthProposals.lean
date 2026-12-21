module

public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR.IntegrationNum1
open OSR OSR.Calculus OSR.IntegrationFindings

def _root_.OSR.Handoff.ReauthProposals.Helpers.repo : String := "OpenSymbolicRules/Integration"

def _root_.OSR.Handoff.ReauthProposals.Helpers.rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def _root_.OSR.Handoff.ReauthProposals.Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := _root_.OSR.Handoff.ReauthProposals.Helpers.repo, locator := legacy, revision := some _root_.OSR.Handoff.ReauthProposals.Helpers.rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Toolkit
