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

def Helpers.integrationRecovered_source (legacy locator revision : String) : Provenance :=
  { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := legacy,
      revision := some "155e92f4dd42b84291dcd3516f4b932857923b98", license := some "MIT" },
    { name := "Rubi", locator, revision := some revision, license := some "MIT" }] }

abbrev Helpers.integrationRecovered_v (s : String) : Expr := .var s

abbrev Helpers.integrationRecovered_z (n : Int) : Expr := .int n

abbrev Helpers.integrationRecovered_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationRecovered_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationRecovered_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationRecovered_root (a b : Expr) : Expr := .app2 .root a b

end

end OSR.Toolkit.Statements
