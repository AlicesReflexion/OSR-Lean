module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Interp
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

theorem integrationRec25_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec25_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec25_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationRec25_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationRec25_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem integrationRec25_ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem integrationRec25_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationRec25_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem integrationRec25_ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem integrationRec25_ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

theorem integrationRec25_ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem integrationRec25_ivex2 : ∃ n, intValue? (2 : α) = some n ∧ 0 ≤ n := ⟨2, integrationRec25_iv2, by norm_num⟩

theorem integrationRec25_ivexInt (z : ℤ) : ∃ n, intValue? (z : α) = some n := ⟨z, intValue?_intCast z⟩

theorem integrationRec25_ivexm1 : ∃ n, intValue? (-1 : α) = some n := ⟨_, integrationRec25_ivm1⟩

theorem integrationRec25_ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem integrationRec25_ivexm4 : ∃ n, intValue? (-4 : α) = some n := ⟨_, integrationRec25_ivm4⟩

theorem integrationRec25_ivexm6 : ∃ n, intValue? (-6 : α) = some n := ⟨_, integrationRec25_ivm6⟩

end

end OSR.Toolkit
