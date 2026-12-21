module

public import OSR.HeadSemantics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-!
# `Gamma`

`hypergeo0#gamma[z]`, defined off the poles `0, -1, -2, …`.  Only a rule that
uses it imports this module and the Mathlib files it needs.
-/

namespace OSR.Heads

noncomputable def gamma : HeadSem where
  sym := ⟨"hypergeo0", "gamma"⟩
  real := some (.point (fun xs => match xs with | [z] => Real.Gamma z | _ => 0)
    (fun xs => match xs with | [z] => ∀ n : ℕ, z ≠ -n | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => Complex.Gamma z | _ => 0)
    (fun xs => match xs with | [z] => ∀ n : ℕ, z ≠ -n | _ => False))

end OSR.Heads
