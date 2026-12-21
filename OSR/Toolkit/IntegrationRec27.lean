module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Interp
public import OSR.Toolkit.IntegrationRec26
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem integrationRec27_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec27_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec27_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationRec27_ivm1 : intValue? (-1 : α) = some (-1) := by
  simpa using intValue?_intCast (α := α) (-1)

theorem ivs : intValue? ((2 : ℂ) + -1) = some 1 := by
  rw [show (2 : ℂ) + -1 = 1 by norm_num]; exact integrationRec27_iv1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- The discontinuity survives the addition of a continuous function. -/
theorem not_continuous_clog_add (Ψ : ℂ → ℂ → ℂ)
    (hΨ : ContinuousAt (fun p : ℂ × ℂ => Ψ p.1 p.2) (-1, -(Real.pi * Complex.I)))
    (hne : Ψ (-1) (Real.pi * Complex.I) ≠ Ψ (-1) (-(Real.pi * Complex.I)))
    (g : ℂ → ℂ) (hg : ContinuousAt g (-1)) :
    ¬ ContinuousAt (fun w => Ψ w (Complex.log w) + g w) (-1) := by
  intro h
  apply not_continuous_clog Ψ hΨ hne
  convert h.sub hg using 1
  funext w
  simp

end

end OSR.Toolkit
