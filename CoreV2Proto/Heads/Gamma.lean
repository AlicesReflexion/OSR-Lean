module

public import CoreV2Proto.Core
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-!
# `Gamma` (core v2 prototype)

A special function added as a head in its own module: nothing in the core
changes, and only a rule that uses `Gamma` imports this module (and the
Mathlib files it needs).
-/

namespace OSR.CoreV2.Heads

/-- `Gamma[z]`, defined off the poles `0, -1, -2, …`. -/
noncomputable def gamma : HeadSem where
  sym := ⟨"hypergeo0", "gamma"⟩
  real := some (.point (fun xs => match xs with | [z] => Real.Gamma z | _ => 0)
    (fun xs => match xs with | [z] => ∀ n : ℕ, z ≠ -n | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => Complex.Gamma z | _ => 0)
    (fun xs => match xs with | [z] => ∀ n : ℕ, z ≠ -n | _ => False))

end OSR.CoreV2.Heads
