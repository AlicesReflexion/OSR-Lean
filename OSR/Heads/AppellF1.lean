module

public import OSR.HeadSemantics
public import OSR.Toolkit.AppellF1

@[expose] public section

/-!
# `AppellF1[a, b₁, b₂, c, x, y]`

Appell's function `F₁(a; b₁, b₂; c; x, y)` (DLMF 16.13.1), continued to `x` and `y` off the cut
`[1, ∞)`.

It is defined here only for `c = a + 1`, which is how RUBI uses it; the generator refuses a rule with
other parameters.  `a` must not be `0, -1, -2, …`, and `x` must be off the cut (over ℝ, `x < 1`)
unless `b₁` is `0, -1, -2, …`; the same holds for `y` and `b₂`.

The definition is an integral along the segment from `(0, 0)` to `(x, y)` (DLMF 16.15.1).
`appellF1_zero` says that it is `₂F₁` for `b₂ = 0`, and `appellF1_ofReal` that the complex function
extends the real one.

Convention: Mathematica's `AppellF1` (reference.wolfram.com/language/ref/AppellF1.html).
Checked numerically with Wolfram Engine 15.0: the integral minus `AppellF1[a, b₁, b₂, a + 1, x, y]` is
below `1e-18` at `(a, b₁, b₂, x, y)` = `(1/2, -1/3, 3/4, -0.3, 0.4)`, `(3/2, 2, -1/2, -1/2, 1/4)`,
`(-1.3, 1/2, 1/3, 0.4, -0.3)`, `(1/3, 1, 3/2, 1/2, 1/2-i/3)`, `(2, 1/2, 1/2, -3, -2)`, and
`(1/2, 1/3, 1, 1+i, -4+i)`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- RUBI's `AppellF1[a, b₁, b₂, c, x, y]`. -/
noncomputable def appellF1 : HeadSem where
  sym := ⟨"rubi1", "AppellF1"⟩
  real := some (.point (fun xs => match xs with
      | [a, b₁, b₂, _, x, y] => realAppellF1 a b₁ b₂ x y | _ => 0)
    (fun xs => match xs with
      | [a, b₁, b₂, c, x, y] => AppellF1Domain (fun x => x < 1) a b₁ b₂ c x y | _ => False))
  complex := some (.point (fun xs => match xs with
      | [a, b₁, b₂, _, x, y] => Toolkit.appellF1 a b₁ b₂ x y | _ => 0)
    (fun xs => match xs with
      | [a, b₁, b₂, c, x, y] =>
        AppellF1Domain (fun z => 1 - z ∈ Complex.slitPlane) a b₁ b₂ c x y
      | _ => False))

end OSR.Heads
