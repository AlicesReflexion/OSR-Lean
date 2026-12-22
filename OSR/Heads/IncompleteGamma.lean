module

public import OSR.HeadSemantics
public import OSR.Toolkit.IncompleteGamma

@[expose] public section

/-!
# `Gamma[a, z]`

RUBI's two-argument `Gamma[a, z] = ∫_z^∞ t^(a-1) e⁻ᵗ dt`, the upper incomplete gamma function
(DLMF 8.2.2); `OSR.Toolkit.IncompleteGamma` has the formula.  (`hypergeo0#gamma` is the
one-argument function.)

Over ℂ it is defined for `z` off the cut `(-∞, 0]`, and for every `z` if `a` is a positive integer,
where the function is entire.  Over ℝ it is defined for `x > 0`, and for every `x` if `a` is a
positive integer; for the other `a` and `x < 0` Mathematica's value is not real.  The value at
`z = 0`, which is `Gamma[a]` for `Re a > 0`, is left out unless `a` is a positive integer.
`complexIncompleteGamma_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `Gamma` (reference.wolfram.com/language/ref/Gamma.html).
Checked numerically with Wolfram Engine 15.0: `Gamma[a, z]` minus the formula is below `1e-10` at
`(a, z) = (0.5, 2), (-1.3, 0.4), (0, 1.5), (-2, 0.7), (1.2+i, -1+0.5i), (-0.7, -2-0.4i), (0, -1+i),
(3, -2), (1, -0.5), (2, 0.3-2i), (4, -3)`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- RUBI's `Gamma[a, z]`. -/
noncomputable def incompleteGamma : HeadSem where
  sym := ⟨"rubi1", "Gamma"⟩
  real := some (.point (fun xs => match xs with | [a, x] => realIncompleteGamma a x | _ => 0)
    (fun xs => match xs with | [a, x] => x ∈ RealGammaDomain a | _ => False))
  complex := some (.point (fun xs => match xs with | [a, z] => complexIncompleteGamma a z | _ => 0)
    (fun xs => match xs with | [a, z] => z ∈ GammaDomain a | _ => False))

end OSR.Heads
