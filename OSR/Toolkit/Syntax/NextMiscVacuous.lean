module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance

@[expose] public section

namespace OSR.Toolkit

open Lean.Parser.Tactic

syntax "miscSimp" simpArgs (location)? : tactic

macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

end OSR.Toolkit
