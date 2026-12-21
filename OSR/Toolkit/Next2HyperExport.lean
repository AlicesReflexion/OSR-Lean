module

public import OSR.Calculus
public import OSR.Export
public import OSR.IntegrationNum1.Provenance
public import OSR.OMObject
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Lean

def next2HyperExport_syntaxJson (r : CRule) : Json := Json.mkObj [
  ("pattern", r.patternOM.toJson), ("replacement", r.replacementOM.toJson),
  ("conditions", Json.arr (r.conditions.map OSR.Export.condJson).toArray)]

def next2HyperExport_delta (old new : CRule) : Json := Json.mkObj [
  ("id", Json.str old.id), ("before", next2HyperExport_syntaxJson old), ("after", next2HyperExport_syntaxJson new)]

end

end OSR.Toolkit
