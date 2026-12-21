module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem ivm5 : intValue? (-5 : α) = some (-5) := by simpa using intValue?_intCast (α := α) (-5)

theorem ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem ivm7 : intValue? (-7 : α) = some (-7) := by simpa using intValue?_intCast (α := α) (-7)

theorem ivm8 : intValue? (-8 : α) = some (-8) := by simpa using intValue?_intCast (α := α) (-8)

theorem ivm9 : intValue? (-9 : α) = some (-9) := by simpa using intValue?_intCast (α := α) (-9)

theorem ivm10 : intValue? (-10 : α) = some (-10) := by simpa using intValue?_intCast (α := α) (-10)

theorem ivm11 : intValue? (-11 : α) = some (-11) := by simpa using intValue?_intCast (α := α) (-11)

theorem ivm12 : intValue? (-12 : α) = some (-12) := by simpa using intValue?_intCast (α := α) (-12)

theorem ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

end OSR.Rubi.S6
