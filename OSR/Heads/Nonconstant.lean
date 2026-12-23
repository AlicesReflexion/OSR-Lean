module

public import OSR.HeadSemantics

@[expose] public section

/-!
# The condition that a function is not constant

`osr1#nonconstant[u]` (`Cond.pred`): `u` is not constant near any point near which it is defined.

A rule for an arbitrary function `u` that leaves out the points where, say, `ln(u)` is on its branch
cut needs it: a constant `u = -1` is on the cut everywhere, and then nothing is left of the rule.  The
condition is on every open set, because `max(0, x) - 1` is constant on a part of the line only.
-/

namespace OSR.Heads

open Filter Topology

variable {𝕜 : Type} [RCLike 𝕜]

def nonconstantMeaning : Meaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [u] => ∀ t, (∀ᶠ v in 𝓝 t, u.dom v) → ¬∀ᶠ v in 𝓝 t, u.val v = u.val t
    | _ => False

/-- The symbol.  Its name is written here only; everything else refers to this definition. -/
def nonconstantSymbol : OMSymbol := ⟨"osr1", "nonconstant"⟩

noncomputable def nonconstant : HeadSem :=
  { sym := nonconstantSymbol, real := some nonconstantMeaning,
    complex := some nonconstantMeaning }

end OSR.Heads
