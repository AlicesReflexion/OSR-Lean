module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Identities between functions

* `osr1#identity[u, v]` (predicate on two functions of `x`): both are defined
  everywhere and equal.  RUBI's `EqQ[u, v]` between terms in `x`.
* `osr1#constant[u]` (predicate on one function of `x`): defined everywhere and
  constant.  RUBI's `FreeQ[u, x]` on a compound `u`, read on values.
-/

namespace OSR.Heads

variable {α : Type}

def identityMeaning : Meaning α :=
  .predicate fun fs _ => match fs with
    | [f, g] => ∀ v, f.dom v ∧ g.dom v ∧ f.val v = g.val v
    | _ => False

def constantMeaning : Meaning α :=
  .predicate fun fs _ => match fs with
    | [f] => ∀ v w, f.dom v ∧ f.val v = f.val w
    | _ => False

def identity : HeadSem :=
  { sym := ⟨"osr1", "identity"⟩, real := some identityMeaning, complex := some identityMeaning }
def constant : HeadSem :=
  { sym := ⟨"osr1", "constant"⟩, real := some constantMeaning, complex := some constantMeaning }

end OSR.Heads
