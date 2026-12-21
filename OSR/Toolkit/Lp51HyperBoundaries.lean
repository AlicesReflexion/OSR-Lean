module

public import OSR.Calculus
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp51HyperBoundaries
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp51HyperBoundaries_iN2 _root_.OSR.Toolkit.lp51HyperBoundaries_iN1 _root_.OSR.Toolkit.lp51HyperBoundaries_i2 _root_.OSR.Toolkit.lp51HyperBoundaries_i1 _root_.OSR.Toolkit.lp51HyperBoundaries_i0
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def _root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness (hyper raise : Bool) (k:String) : ℝ :=
  if k="a" then 2 else if k="e" then (if hyper then 1 else -1) else if k="p" && raise then -2 else 1

theorem intHalfShift {p:ℝ} {a b:ℤ} (ha:intValue? p=some a)
    (hb : intValue? (p+(1/2))=some b ∨ intValue? (p+ -(1/2))=some b) : False := by
  have P := (intValue?_eq _ _).1 ha
  rcases hb with h | h
  · have H := (intValue?_eq _ _).1 h
    have e : (2:ℤ)*(b-a)=1 := by exact_mod_cast (show (2:ℝ)*((b:ℝ)-(a:ℝ))=1 by linarith)
    omega
  · have H := (intValue?_eq _ _).1 h
    have e : (2:ℤ)*(a-b)=1 := by exact_mod_cast (show (2:ℝ)*((a:ℝ)-(b:ℝ))=1 by linarith)
    omega

end

end OSR.Toolkit
