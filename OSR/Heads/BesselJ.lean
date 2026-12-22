module

public import OSR.HeadSemantics
public import OSR.Toolkit.BesselJ

@[expose] public section

/-!
# `BesselJ[n, z]`

The Bessel function of the first kind, `J_n(z) = (z/2)^n Σ (-1)^k (z/2)^(2k) / (k! Γ(n + k + 1))`
(DLMF 10.2.2), which is Mathlib's `Complex.besselJ`.

For an integer `n` it is defined everywhere.  For any other `n` it is defined over ℂ off the cut
`(-∞, 0]` of `(z/2)^n`, and over ℝ for `x > 0`.  `besselJ_ofReal` says that the complex function
extends the real one.

Convention: Mathematica's `BesselJ` (reference.wolfram.com/language/ref/BesselJ.html).
Checked numerically with Wolfram Engine 15.0: `BesselJ[n, z]` minus the formula is below `1e-15` at
`(n, z) = (0, 2.3), (1, -1.7), (3, 0.4-2i), (-2, 1.1+0.3i), (0.5, 2.2), (-1.3, 0.7+1.1i),
(0.7+0.2i, -1.2-0.4i), (2, -3.5+0.1i)`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- RUBI's `BesselJ[n, z]`. -/
noncomputable def besselJ : HeadSem where
  sym := ⟨"rubi1", "BesselJ"⟩
  real := some (.point (fun xs => match xs with | [n, x] => realBesselJ n x | _ => 0)
    (fun xs => match xs with | [n, x] => 0 < x ∨ ∃ k : ℤ, n = k | _ => False))
  complex := some (.point (fun xs => match xs with | [n, z] => Complex.besselJ n z | _ => 0)
    (fun xs => match xs with | [n, z] => z ∈ Complex.slitPlane ∨ ∃ k : ℤ, n = k | _ => False))

end OSR.Heads
