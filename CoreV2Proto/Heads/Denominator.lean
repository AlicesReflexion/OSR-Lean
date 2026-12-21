module

public import CoreV2Proto.Core

@[expose] public section

/-!
# `Denominator` (core v2 prototype)

Rubi's `Denominator[m]` on a rational number is a function of its value:
the least `k > 0` with `k m` an integer.  It is defined exactly where the
value is rational.
-/

namespace OSR.CoreV2.Heads

/-- The rational number a value equals, if any. -/
noncomputable def ratValue? {α : Type} [Field α] [CharZero α] (v : α) : Option ℚ :=
  open Classical in if h : ∃ q : ℚ, (q : α) = v then some h.choose else none

/-- `Denominator[m]` in a field of characteristic zero. -/
noncomputable def denominatorMeaning {α : Type} [Field α] [CharZero α] : Meaning α :=
  .point (fun xs => match xs with
      | [v] => match ratValue? v with
        | some q => (q.den : α)
        | none => 0
      | _ => 0)
    (fun xs => match xs with
      | [v] => ∃ q : ℚ, (q : α) = v
      | _ => False)

noncomputable def denominator : HeadSem :=
  { sym := ⟨"rubi1", "Denominator"⟩, real := some denominatorMeaning,
    complex := some denominatorMeaning }

end OSR.CoreV2.Heads
