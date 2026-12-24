module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Conditions on the domain of a function that a substitution is applied to

`osr1#defined_near[u, g]` (`Cond.pred`): at every point `t` near which `u(g(x))` is defined, `u` is defined
near `g(t)`.

A rule `∫ u(g(x)) g'(x) dx = (∫ u(y) dy)[y = g(x)]` for an arbitrary function `u` needs it where `g'` is
0. For `g(x) = x^2` and a `u` that is defined for `y ≥ 0` only, `u(g(x))` is defined near `x = 0`, but `u`
has no antiderivative near `y = 0`. The condition holds for every `u` whose domain is open, for instance if
`u` is defined everywhere.

`osr1#open_domain[u]`: `u` is defined near every point where it is defined. This is the condition for a rule whose
`g` has powers with symbolic exponents, because conditions on functions read only integer exponents.
-/

namespace OSR.Heads

open Filter Topology

variable {𝕜 : Type} [RCLike 𝕜]

def definedNearMeaning : Meaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [u, g] => ∀ t, (∀ᶠ v in 𝓝 t, g.dom v ∧ u.dom (g.val v)) → ∀ᶠ y in 𝓝 (g.val t), u.dom y
    | _ => False

noncomputable def definedNear : HeadSem :=
  { sym := ⟨"osr1", "defined_near"⟩, real := some definedNearMeaning, complex := some definedNearMeaning }

def openDomainMeaning : Meaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [u] => ∀ t, u.dom t → ∀ᶠ y in 𝓝 t, u.dom y
    | _ => False

noncomputable def openDomain : HeadSem :=
  { sym := ⟨"osr1", "open_domain"⟩, real := some openDomainMeaning, complex := some openDomainMeaning }

end OSR.Heads
