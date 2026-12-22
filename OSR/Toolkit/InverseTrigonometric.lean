module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.IntegrationFindings
public import OSR.SymDeriv

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the inverse trigonometric sections. -/

namespace OSR.NextInv

section
open OSR OSR.SymDeriv Filter Topology

theorem normalRoot (c t : ℝ) :
    Real.sqrt (1-(c*t)^2) = Real.sqrt (1 + -(c^2*t^2)) := by congr 1; ring

end

end OSR.NextInv

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem real_arccos_eq (u : ℝ) : OSR.Interp.real.fn .arccos u = Real.arccos u := rfl

theorem real_arcsin_eq (u : ℝ) : OSR.Interp.real.fn .arcsin u = Real.arcsin u := rfl

end

end OSR.Toolkit
