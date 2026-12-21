module

public import OSR.HeadSemantics

@[expose] public section

/-!
# The derivative

`calculus1#diff[u, x]` at a point `t` (RUBI's `D[u, x]` with `u` a term in
`x`, read at `x = t`): the derivative of `u` at `t`; defined when `u` is
defined near `t` and differentiable at `t`.
-/

namespace OSR.Heads

open Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

noncomputable def derivativeMeaning : Meaning 𝕜 :=
  .binder (fun fs xs => match fs, xs with
      | [f], [t] => deriv f t
      | _, _ => 0)
    (fun fs xs => match fs, xs with
      | [f], [t] => (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt 𝕜 f.val t
      | _, _ => False)

noncomputable def derivative : HeadSem :=
  { sym := ⟨"calculus1", "diff"⟩, real := some derivativeMeaning,
    complex := some derivativeMeaning }

end OSR.Heads
