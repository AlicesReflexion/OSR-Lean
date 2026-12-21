module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Rule

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open Calculus

def Helpers.integrationBounds_source (legacy locator revision : String) : Provenance :=
  { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := legacy,
      revision := some "f44efdaaed1da9f7200fc19564070cc7a1e490b5", license := some "MIT" },
    { name := "Rubi", locator, revision := some revision, license := some "MIT" }] }

abbrev Helpers.integrationBounds_v (s : String) : Expr := .var s

abbrev Helpers.integrationBounds_z (n : Int) : Expr := .int n

abbrev Helpers.integrationBounds_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationBounds_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationBounds_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationBounds_root (a b : Expr) : Expr := .app2 .root a b

end

end OSR.Toolkit.Statements
