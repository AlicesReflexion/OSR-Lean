module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationFindings
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp37OtherCarriers
public import OSR.Toolkit.LocalSimp.SourceLogProjection
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SourceLogProjection

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_6

section
attribute [local simp] _root_.OSR.Toolkit.lp37OtherCarriers_readTwo _root_.OSR.Toolkit.lp37OtherCarriers_readNegOne
open OSR OSR.Calculus Filter Topology

def sample (s : String) : ℝ :=
  if s="a" then -2 else if s="b" ∨ s="A" ∨ s="e" then 1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.sourceLogProjection_readTwo _root_.OSR.Toolkit.sourceLogProjection_readNegOne
open OSR OSR.Calculus Filter Topology

def transverse : Cond := .eq (_root_.OSR.Handoff.SourceLogProjection.Helpers.add (_root_.OSR.Handoff.SourceLogProjection.Helpers.mul (_root_.OSR.Handoff.SourceLogProjection.Helpers.v "c") (_root_.OSR.Handoff.SourceLogProjection.Helpers.v "B")) (_root_.OSR.Handoff.SourceLogProjection.Helpers.mul (_root_.OSR.Handoff.SourceLogProjection.Helpers.mul (.int (-1)) (_root_.OSR.Handoff.SourceLogProjection.Helpers.v "b")) (_root_.OSR.Handoff.SourceLogProjection.Helpers.v "C"))) (.int 0)

def transverse22 : Cond := .eq (_root_.OSR.Handoff.SourceLogProjection.Helpers.mul (_root_.OSR.Handoff.SourceLogProjection.Helpers.v "b") (_root_.OSR.Handoff.SourceLogProjection.Helpers.v "C")) (.int 0)

def slopeGuard : Cond := .ne (_root_.OSR.Handoff.SourceLogProjection.Helpers.v "e") (.int 0)

end

end OSR.Rubi.S4_1_6
