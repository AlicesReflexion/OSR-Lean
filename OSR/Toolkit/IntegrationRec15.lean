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

theorem integrationRec15_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec15_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec15_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationRec15_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationRec15_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem integrationRec15_ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem integrationRec15_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationRec15_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem integrationRec15_ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem integrationRec15_ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

theorem integrationRec15_ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem integrationRec15_ivex2 : ∃ n, intValue? (2 : α) = some n ∧ 0 ≤ n := ⟨2, integrationRec15_iv2, by norm_num⟩

theorem integrationRec15_ivexInt (z : ℤ) : ∃ n, intValue? (z : α) = some n := ⟨z, intValue?_intCast z⟩

theorem integrationRec15_ivexm1 : ∃ n, intValue? (-1 : α) = some n := ⟨_, integrationRec15_ivm1⟩

theorem integrationRec15_ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem integrationRec15_ivexm4 : ∃ n, intValue? (-4 : α) = some n := ⟨_, integrationRec15_ivm4⟩

theorem integrationRec15_ivexm6 : ∃ n, intValue? (-6 : α) = some n := ⟨_, integrationRec15_ivm6⟩

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem integrationRec15_rsin1 : Real.sin 1 ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'

theorem integrationRec15_csin1 : Complex.sin 1 ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast integrationRec15_rsin1

end

end OSR.Toolkit
