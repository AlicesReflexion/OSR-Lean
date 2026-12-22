module

public import OSR.HeadSemantics
public import OSR.Toolkit.PolyGamma

@[expose] public section

/-!
# `PolyGamma[n, z]`

For an integer `n ≥ 0` the `n`-th derivative of the digamma function (DLMF 5.15), for `n = -1` the
logarithmic gamma function, and for `n = -2, -3, …` its repeated integrals from `0`;
`OSR.Toolkit.PolyGamma` has the definitions.  Other orders, for which Mathematica has a fractional
derivative, are left without a meaning.

Over ℂ it is defined off the poles `0, -1, -2, …` for `n ≥ 0`, and off the cut `(-∞, 0]` for `n < 0`.
Over ℝ it is defined off the poles for `n ≥ 0`, and for `x > 0` for `n < 0`; Mathematica's value is not
real for `n < 0` and `x < 0`.  `complexPolyGamma_ofReal` says that the complex function extends the
real one.

Convention: Mathematica's `PolyGamma` (reference.wolfram.com/language/ref/PolyGamma.html).
Checked numerically with Wolfram Engine 15.0: `PolyGamma[n, z]` minus the formula is below `1e-9` for
`n = -1, -2` at `z = 0.4, 2.7, -1.3+0.4i, -0.6-1.1i, -3.2-0.3i, 2+3i` and for `n = -3` at the first four;
for `n = 1` it agrees with a difference quotient of `PolyGamma[0, z]` at
`z = -1.5, 0.7, -2.4+0.2i`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- RUBI's `PolyGamma[n, z]`. -/
noncomputable def polyGamma : HeadSem where
  sym := ⟨"rubi1", "PolyGamma"⟩
  real := some (.point (fun xs => match xs with | [n, x] => realPolyGamma n x | _ => 0)
    (fun xs => match xs with | [n, x] => x ∈ RealPolyGammaDomain n | _ => False))
  complex := some (.point (fun xs => match xs with | [n, z] => complexPolyGamma n z | _ => 0)
    (fun xs => match xs with | [n, z] => z ∈ PolyGammaDomain n | _ => False))

end OSR.Heads
