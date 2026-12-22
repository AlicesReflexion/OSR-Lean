module

public import OSR.HeadSemantics
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# The binomial coefficient

`combinat1#binomial[n, k]` (RUBI's `Binomial[n, k]`): the number of ways to
choose `k` of `n` things; defined when both values are natural numbers.
-/

namespace OSR.Heads

variable {α : Type} [Field α] [CharZero α]

/-- The natural number a value equals (`0` if there is none). -/
noncomputable def natValue (v : α) : ℕ :=
  open Classical in if h : ∃ m : ℕ, (m : α) = v then h.choose else 0

@[simp] theorem natValue_cast (m : ℕ) : natValue (m : α) = m := by
  have h : ∃ k : ℕ, (k : α) = (m : α) := ⟨m, rfl⟩
  unfold natValue
  rw [dite_eq_left h]
  exact Nat.cast_injective h.choose_spec

noncomputable def binomialMeaning : Meaning α :=
  .point (fun xs => match xs with
      | [n, k] => ((natValue n).choose (natValue k) : α)
      | _ => 0)
    (fun xs => match xs with
      | [n, k] => (∃ m : ℕ, (m : α) = n) ∧ ∃ m : ℕ, (m : α) = k
      | _ => False)

noncomputable def binomial : HeadSem :=
  { sym := ⟨"combinat1", "binomial"⟩, real := some binomialMeaning, complex := some binomialMeaning }

end OSR.Heads
