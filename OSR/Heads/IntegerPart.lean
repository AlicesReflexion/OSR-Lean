module

public import OSR.HeadSemantics

@[expose] public section

/-!
# `IntPart` and `FracPart`

RUBI's `IntPart[m]` (the integer part, rounding toward zero) and
`FracPart[m] = m - IntPart[m]`, on real values.  They have no complex meaning
here: a rule using them is stated over ℝ.
-/

namespace OSR.Heads

/-- The integer part of a real number, rounding toward zero. -/
noncomputable def intPart (v : ℝ) : ℤ := if 0 ≤ v then ⌊v⌋ else ⌈v⌉

noncomputable def integerPart : HeadSem :=
  { sym := ⟨"rubi1", "IntPart"⟩,
    real := some (.point (fun xs => match xs with | [v] => (intPart v : ℝ) | _ => 0)
      (fun xs => ∃ v, xs = [v])) }

noncomputable def fractionalPart : HeadSem :=
  { sym := ⟨"rubi1", "FracPart"⟩,
    real := some (.point (fun xs => match xs with | [v] => v - (intPart v : ℝ) | _ => 0)
      (fun xs => ∃ v, xs = [v])) }

end OSR.Heads
