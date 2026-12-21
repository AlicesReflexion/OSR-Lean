module

public import OSR.Calculus
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_3

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.3 #22: rewriting as the same integral. -/
theorem rubi513r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions
      rule30.body rule30.result
      rule30.integrals := by
  intro env _ t hF
  simp [rule30, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule30_fractional_real : rule30.HoldsF .real :=
  rubi513r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule30_fractional_complex : rule30.HoldsF .complex :=
  rubi513r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S5_1_3
