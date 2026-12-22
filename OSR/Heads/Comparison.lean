module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Conditions on functions

RUBI's tests of terms that depend on `x`, read on their values.  Each is a
predicate head (`Cond.pred`) and says something at every point where the
functions are defined (or defined nearby):

* `osr1#agree[f, g]`: `f = g` wherever both are defined (`EqQ`);
* `osr1#apart[f, g]`: `f ≠ g` wherever both are defined (`NeQ`);
* `osr1#above[f, g]`: `f - g` is a positive real number wherever both are
  defined (`PosQ` and `NegQ` of a term that is constant on every interval);
* `osr1#differentiable[u]`: `u` is differentiable at every point near which it
  is defined;
* `osr1#piecewiseLinear[u]`: one constant is the derivative of `u` at every
  point near which it is defined (`PiecewiseLinearQ`).

`osr1#identity` (`OSR/Heads/Identity`) asks in addition that the two functions
are defined everywhere.
-/

namespace OSR.Heads

open Filter Topology

variable {𝕜 : Type} [RCLike 𝕜]

def agreeMeaning : Meaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [f, g] => ∀ v, f.dom v → g.dom v → f.val v = g.val v
    | _ => False

def agree : HeadSem :=
  { sym := ⟨"osr1", "agree"⟩, real := some agreeMeaning, complex := some agreeMeaning }

def apartMeaning : Meaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [f, g] => ∀ v, f.dom v → g.dom v → f.val v ≠ g.val v
    | _ => False

def apart : HeadSem :=
  { sym := ⟨"osr1", "apart"⟩, real := some apartMeaning, complex := some apartMeaning }

def aboveMeaning : Meaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [f, g] => ∀ v, f.dom v → g.dom v → ∃ r : ℝ, 0 < r ∧ f.val v = g.val v + (r : 𝕜)
    | _ => False

noncomputable def above : HeadSem :=
  { sym := ⟨"osr1", "above"⟩, real := some aboveMeaning, complex := some aboveMeaning }

def differentiableMeaning : Meaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [u] => ∀ v, (∀ᶠ w in 𝓝 v, u.dom w) → DifferentiableAt 𝕜 u.val v
    | _ => False

noncomputable def differentiable : HeadSem :=
  { sym := ⟨"osr1", "differentiable"⟩, real := some differentiableMeaning,
    complex := some differentiableMeaning }

def piecewiseLinearMeaning : Meaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [u] => ∃ c : 𝕜, c ≠ 0 ∧ ∀ v, (∀ᶠ w in 𝓝 v, u.dom w) → HasDerivAt u.val c v
    | _ => False

noncomputable def piecewiseLinear : HeadSem :=
  { sym := ⟨"osr1", "piecewiseLinear"⟩, real := some piecewiseLinearMeaning,
    complex := some piecewiseLinearMeaning }

end OSR.Heads
