module

public import OSR.HeadSemantics

@[expose] public section

/-!
# `Numerator` and `Denominator`

RUBI's `Numerator[m]` and `Denominator[m]` on a rational number are functions
of its value (lowest terms, positive denominator); they are defined exactly
where the value is rational.
-/

namespace OSR.Heads

variable {α : Type} [Field α] [CharZero α]

/-- The rational number a value equals, if any. -/
noncomputable def ratValue? (v : α) : Option ℚ :=
  open Classical in if h : ∃ q : ℚ, (q : α) = v then some h.choose else none

theorem ratValue?_cast (q : ℚ) : ratValue? (q : α) = some q := by
  have h : ∃ r : ℚ, (r : α) = (q : α) := ⟨q, rfl⟩
  unfold ratValue?
  rw [dite_eq_left h]
  exact congrArg some (Rat.cast_injective h.choose_spec)

/-- A head on one rational value. -/
noncomputable def onRational (g : ℚ → ℤ) : Meaning α :=
  .point (fun xs => match xs with
      | [v] => match ratValue? v with
        | some q => (g q : α)
        | none => 0
      | _ => 0)
    (fun xs => match xs with
      | [v] => ∃ q : ℚ, (q : α) = v
      | _ => False)

noncomputable def denominator : HeadSem :=
  { sym := ⟨"rubi1", "Denominator"⟩, real := some (onRational fun q => q.den),
    complex := some (onRational fun q => q.den) }
noncomputable def numerator : HeadSem :=
  { sym := ⟨"rubi1", "Numerator"⟩, real := some (onRational fun q => q.num),
    complex := some (onRational fun q => q.num) }

end OSR.Heads
