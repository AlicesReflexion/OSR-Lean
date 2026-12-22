module

public import OSR.Heads.Rational
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Finite sums over integers

`arith1#sum[u, k, a, b]` (binder in `k`, applied to `a` and `b`; Mathematica's
`Sum[u, {k, a, b}]`): the sum of `u` over the integers `k` with `a ≤ k ≤ b`.
It is defined when `a` is an integer, `b` is a rational number (the last index
is its integer part), and `u` is defined at each of these `k`.  A sum with no
terms is `0`.
-/

namespace OSR.Heads

variable {α : Type} [Field α] [CharZero α]

/-- The integers from `a` to `b`; none unless both are rational. -/
noncomputable def sumRange (a b : α) : Finset ℤ :=
  match ratValue? a, ratValue? b with
  | some p, some q => Finset.Icc ⌈p⌉ ⌊q⌋
  | _, _ => ∅

theorem sumRange_cast (m : ℤ) (q : ℚ) : sumRange (m : α) (q : α) = Finset.Icc m ⌊q⌋ := by
  have h : ratValue? (m : α) = some (m : ℚ) := by simpa using ratValue?_cast (α := α) (m : ℚ)
  simp [sumRange, h, ratValue?_cast]

noncomputable def finiteSumMeaning : Meaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f], [a, b] => ∑ k ∈ sumRange a b, f (k : α)
      | _, _ => 0)
    (fun fs xs => match fs, xs with
      | [f], [a, b] => (∃ m : ℤ, (m : α) = a) ∧ (∃ q : ℚ, (q : α) = b) ∧
          ∀ k ∈ sumRange a b, f.dom (k : α)
      | _, _ => False)

noncomputable def finiteSum : HeadSem :=
  { sym := ⟨"arith1", "sum"⟩, real := some finiteSumMeaning, complex := some finiteSumMeaning }

end OSR.Heads
