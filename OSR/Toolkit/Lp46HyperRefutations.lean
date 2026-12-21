module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import OSR.Calculus
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp46HyperRefutations
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp46HyperRefutations_iN _root_.OSR.Toolkit.lp46HyperRefutations_i2 _root_.OSR.Toolkit.lp46HyperRefutations_i1
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option linter.unusedSimpArgs false

def lp46HyperRefutations_zeroScale (k:String) : ℝ := if k="c" ∨ k="e" then 0 else 1

end

end OSR.Toolkit
