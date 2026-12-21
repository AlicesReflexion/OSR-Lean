module

public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {α : Type} [Field α] [CharZero α]

theorem integrationBounds_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationBounds_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationBounds_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationBounds_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationBounds_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem iv5 : intValue? (5 : α) = some 5 := by simpa using intValue?_intCast (α := α) 5

theorem iv6 : intValue? (6 : α) = some 6 := by simpa using intValue?_intCast (α := α) 6

theorem iv7 : intValue? (7 : α) = some 7 := by simpa using intValue?_intCast (α := α) 7

theorem iv8 : intValue? (8 : α) = some 8 := by simpa using intValue?_intCast (α := α) 8

theorem iv9 : intValue? (9 : α) = some 9 := by simpa using intValue?_intCast (α := α) 9

theorem iv10 : intValue? (10 : α) = some 10 := by simpa using intValue?_intCast (α := α) 10

theorem iv11 : intValue? (11 : α) = some 11 := by simpa using intValue?_intCast (α := α) 11

theorem iv12 : intValue? (12 : α) = some 12 := by simpa using intValue?_intCast (α := α) 12

theorem integrationBounds_ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem integrationBounds_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationBounds_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem integrationBounds_ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem integrationBounds_ivm5 : intValue? (-5 : α) = some (-5) := by simpa using intValue?_intCast (α := α) (-5)

theorem integrationBounds_ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem integrationBounds_ivm7 : intValue? (-7 : α) = some (-7) := by simpa using intValue?_intCast (α := α) (-7)

theorem integrationBounds_ivm8 : intValue? (-8 : α) = some (-8) := by simpa using intValue?_intCast (α := α) (-8)

theorem integrationBounds_ivm9 : intValue? (-9 : α) = some (-9) := by simpa using intValue?_intCast (α := α) (-9)

theorem integrationBounds_ivm10 : intValue? (-10 : α) = some (-10) := by simpa using intValue?_intCast (α := α) (-10)

theorem integrationBounds_ivm11 : intValue? (-11 : α) = some (-11) := by simpa using intValue?_intCast (α := α) (-11)

theorem integrationBounds_ivm12 : intValue? (-12 : α) = some (-12) := by simpa using intValue?_intCast (α := α) (-12)

theorem integrationBounds_ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem integrationBounds_ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

end

end OSR.Toolkit
