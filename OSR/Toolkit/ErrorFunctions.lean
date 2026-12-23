module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.WithExt
public import OSR.Heads.Erf
public import OSR.Heads.Erfi
public import OSR.Toolkit.SquareRootCalc

@[expose] public section

/-!
# Error functions, for both domains

Rubi's results with `Erf` and `Erfi` have the argument `√u / √c` or `(c + d x) √k`, and a factor
`√(π c)`.  `ErfCalc` collects what their proofs use (`RootCalc`, in `SquareRootCalc`, does so for
the roots), so that one proof serves ℝ and ℂ.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `I` reads `Erf` as `erf` and `Erfi` as `erfi`. -/
structure ErfCalc (I : Interp 𝕜) (erf erfi : 𝕜 → 𝕜) : Prop where
  erf_deriv : ∀ z, HasDerivAt erf (2 / I.root I.pi 2 * I.exp (-z ^ 2)) z
  erfi_deriv : ∀ z, HasDerivAt erfi (2 / I.root I.pi 2 * I.exp (z ^ 2)) z

theorem ErfCalc.real (E : Ext ℝ) :
    ErfCalc (Interp.real.withExt E) Heads.realErf Heads.realErfi :=
  ⟨Heads.hasDerivAt_realErf, Heads.hasDerivAt_realErfi⟩

theorem ErfCalc.complex (E : Ext ℂ) :
    ErfCalc (Interp.complex.withExt E) Heads.complexErf Heads.complexErfi := by
  constructor <;> intro z <;> change HasDerivAt _ (2 / FnC.sqrt (Real.pi : ℂ) * _) z <;>
    rw [complex_sqrt_pi]
  · exact Heads.hasDerivAt_complexErf z
  · exact Heads.hasDerivAt_complexErfi z

end OSR.Toolkit
