module

public import OSR.HeadSemantics
public import OSR.Toolkit.HurwitzZeta

@[expose] public section

/-!
# `Zeta[s, a]`

The Hurwitz zeta function `ζ(s, a) = Σ (n + a)^(-s)` for `Re s > 1` (DLMF 25.11.1), and its analytic
continuation in `s`; `OSR.Toolkit.HurwitzZeta` has the definition.  It is defined for `s ≠ 1` and
`Re a > 0` over ℂ, and for `s ≠ 1` and `a > 0` over ℝ.  `hurwitz_ofReal` says that the complex function
extends the real one.

Convention: Mathematica's `Zeta[s, a]` (reference.wolfram.com/language/ref/Zeta.html), which is
`Σ ((n + a)²)^(-s/2)`; for `Re a > 0` its terms are `(n + a)^(-s)`.  For `Re a < 0` the terms differ, and
the function has no meaning here.
Checked numerically with Wolfram Engine 15.0: `Zeta[s, a]` minus the series is below `1e-10` at
`(s, a) = (2.5, 0.7), (3, 1.4+2i), (2.2+i, 0.3-1.1i)`; the recursion `ζ(s) - s ∫₁ᵃ ζ(s + 1, t) dt` that
defines the continuation holds for `Zeta` within `2e-12` at `(s, a) = (1.5, 0.4), (0.5, 2.3),
(-0.7, 0.6+1.2i), (-1, 1.9), (-2, 0.8-0.7i), (0.3+2i, 0.5+0.4i), (-1.4-i, 2+3i)`; and `Zeta[0, a]` is
`1/2 - a` at `a = 0.3, 2.1+i`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- RUBI's `Zeta[s, a]`. -/
noncomputable def zeta : HeadSem where
  sym := ⟨"rubi1", "Zeta"⟩
  real := some (.point (fun xs => match xs with | [s, a] => realHurwitz s a | _ => 0)
    (fun xs => match xs with | [s, a] => s ≠ 1 ∧ 0 < a | _ => False))
  complex := some (.point (fun xs => match xs with | [s, a] => hurwitz s a | _ => 0)
    (fun xs => match xs with | [s, a] => s ≠ 1 ∧ 0 < a.re | _ => False))

end OSR.Heads
