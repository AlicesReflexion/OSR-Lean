module

public import OSR.Heads.Erf

@[expose] public section

/-!
# `Erfc`

`erfc z = 1 - erf z`, entire, so defined everywhere over ℝ and over ℂ.

Convention: Mathematica's `Erfc` (reference.wolfram.com/language/ref/Erfc.html;
DLMF 7.2.2).  Checked numerically with Wolfram Engine 15.0 at the points listed in
`OSR/Heads/Erf.lean`.
-/

namespace OSR.Heads

/-- The real complementary error function `1 - erf x`. -/
noncomputable def realErfc (x : ℝ) : ℝ := 1 - realErf x

/-- The complex complementary error function `1 - erf z`. -/
noncomputable def complexErfc (z : ℂ) : ℂ := 1 - complexErf z

theorem hasDerivAt_realErfc (x : ℝ) :
    HasDerivAt realErfc (-(2 / √Real.pi * Real.exp (-x ^ 2))) x :=
  (hasDerivAt_realErf x).const_sub 1

theorem hasDerivAt_complexErfc (z : ℂ) :
    HasDerivAt complexErfc (-(2 / (√Real.pi : ℝ) * Complex.exp (-z ^ 2))) z :=
  (hasDerivAt_complexErf z).const_sub 1

/-- The complex function extends the real one. -/
theorem complexErfc_ofReal (x : ℝ) : complexErfc x = realErfc x := by
  rw [complexErfc, complexErf_ofReal, realErfc]
  push_cast
  rfl

/-- RUBI's `Erfc[z]`. -/
noncomputable def erfc : HeadSem where
  sym := ⟨"rubi1", "Erfc"⟩
  real := some (.point (fun xs => match xs with | [z] => realErfc z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))
  complex := some (.point (fun xs => match xs with | [z] => complexErfc z | _ => 0)
    (fun xs => match xs with | [_] => True | _ => False))

end OSR.Heads
