module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp37AlgebraRec
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37AlgebraRec_intAtP4 _root_.OSR.Toolkit.lp37AlgebraRec_intAtP3 _root_.OSR.Toolkit.lp37AlgebraRec_intAtP2 _root_.OSR.Toolkit.lp37AlgebraRec_intAtP1 _root_.OSR.Toolkit.lp37AlgebraRec_intAtP0 _root_.OSR.Toolkit.lp37AlgebraRec_intAtN4 _root_.OSR.Toolkit.lp37AlgebraRec_intAtN3 _root_.OSR.Toolkit.lp37AlgebraRec_intAtN2 _root_.OSR.Toolkit.lp37AlgebraRec_intAtN1
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem lp37AlgebraRec_affineDeriv (a b t : ℝ) :
    HasDerivAt (fun x => a + b*x) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

end

end OSR.Toolkit
