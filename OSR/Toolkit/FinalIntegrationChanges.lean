module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.Export
public import OSR.Handoff.Final322Mobius
public import OSR.Handoff.FinalInverseLocal
public import OSR.Handoff.FinalRadicalChart
public import OSR.Handoff.FinalRadicalDouble
public import OSR.Handoff.FinalSubst
public import OSR.IntegrationNum1.Provenance
public import OSR.OMObject
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Lean

def finalIntegrationChanges_syntaxJson (r : CRule) : Json := Json.mkObj [
  ("pattern", r.patternOM.toJson), ("replacement", r.replacementOM.toJson),
  ("conditions", Json.arr (r.conditions.map OSR.Export.condJson).toArray)]

def finalIntegrationChanges_delta (old new : CRule) : Json := Json.mkObj [
  ("id", Json.str old.id), ("before", finalIntegrationChanges_syntaxJson old), ("after", finalIntegrationChanges_syntaxJson new)]

end

end OSR.Toolkit
