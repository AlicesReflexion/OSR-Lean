module

public import OSR.HeadSemantics
public import OSR.Toolkit.Hypergeometric2F1

@[expose] public section

/-!
# `Hypergeometric2F1[a, b, c, z]`

The hypergeometric function `₂F₁(a, b; c; z)` (DLMF 15.2.1), continued to the plane cut along
`[1, ∞)`.

It is defined here only for `c = b + 1` or `c = a + 1`, which is how RUBI uses it; the generator
refuses a rule with other parameters.  With `c = b + 1`, `b` must not be `0, -1, -2, …`, and `z` must
be off the cut (over ℝ, `x < 1`) unless `a` is `0, -1, -2, …`, where the function is a polynomial in
`z`; with `c = a + 1` the same holds with `a` and `b` exchanged.  Mathematica also gives a value for
`b = 0`, which is `1`, and on the cut; this head has none there.

The definition is an integral along the segment `[0, z]`.  `hypergeometric2F1_eq` says that it is the
sum of the hypergeometric series (Mathlib's `₂F₁`) for `‖z‖ < 1`, and `hypergeometric2F1_ofReal` that
the complex function extends the real one.

Convention: Mathematica's `Hypergeometric2F1`
(reference.wolfram.com/language/ref/Hypergeometric2F1.html).
Checked numerically with Wolfram Engine 15.0: the integral minus `Hypergeometric2F1[a, b, b + 1, z]` is
below `1e-18` at `(a, b, z)` = `(1/2, 3/2, -2.3)`, `(1.3, 0.7, 2+i)`, `(-0.3, -1.7, -3)`,
`(2, -1/2+i/3, 3-2i)`, `(-2, 5/4, 3.7)`, `(1/2, 1/3, 0.95)`, `(7/3, -5/2, -1+4i)`, and
`(1, 2+i, -0.2+2i)`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- RUBI's `Hypergeometric2F1[a, b, c, z]`. -/
noncomputable def hypergeometric2F1 : HeadSem where
  sym := ⟨"rubi1", "Hypergeometric2F1"⟩
  real := some (.point (fun xs => match xs with
      | [a, b, c, x] => realHypergeometric2F1 a b c x | _ => 0)
    (fun xs => match xs with
      | [a, b, c, x] => Hypergeometric2F1Domain (fun x => x < 1) a b c x | _ => False))
  complex := some (.point (fun xs => match xs with
      | [a, b, c, z] => Toolkit.hypergeometric2F1 a b c z | _ => 0)
    (fun xs => match xs with
      | [a, b, c, z] => Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) a b c z
      | _ => False))

end OSR.Heads
