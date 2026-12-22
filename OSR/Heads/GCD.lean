module

public import OSR.HeadSemantics
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

/-!
# The greatest common divisor

`arith1#gcd[m, n]` (RUBI's `GCD[m, n]`): the nonnegative greatest common
divisor; defined when both values are integers.
-/

namespace OSR.Heads

variable {α : Type} [Field α] [CharZero α]

/-- The integer a value equals (`0` if there is none). -/
noncomputable def intValue (v : α) : ℤ :=
  open Classical in if h : ∃ m : ℤ, (m : α) = v then h.choose else 0

@[simp] theorem intValue_cast (m : ℤ) : intValue (m : α) = m := by
  have h : ∃ k : ℤ, (k : α) = (m : α) := ⟨m, rfl⟩
  unfold intValue
  rw [dite_eq_left h]
  exact Int.cast_injective h.choose_spec

noncomputable def gcdMeaning : Meaning α :=
  .point (fun xs => match xs with
      | [a, b] => (Int.gcd (intValue a) (intValue b) : α)
      | _ => 0)
    (fun xs => match xs with
      | [a, b] => (∃ m : ℤ, (m : α) = a) ∧ ∃ n : ℤ, (n : α) = b
      | _ => False)

noncomputable def greatestCommonDivisor : HeadSem :=
  { sym := ⟨"arith1", "gcd"⟩, real := some gcdMeaning, complex := some gcdMeaning }

end OSR.Heads
