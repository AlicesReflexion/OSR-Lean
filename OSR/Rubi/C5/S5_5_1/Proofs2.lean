module

public import OSR.Calculus
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_5_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_5_1

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.5.1 #29: rewriting as the same integral. -/
theorem rubi551r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions
      rule35.body rule35.result
      rule35.integrals := by
  intro env _ t hF
  simp [rule35, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule35_fractional_real : rule35.HoldsF .real :=
  rubi551r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
  rubi551r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.1 #30: rewriting as the same integral. -/
theorem rubi551r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule36.conditions
      rule36.body rule36.result
      rule36.integrals := by
  intro env _ t hF
  simp [rule36, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule36_fractional_real : rule36.HoldsF .real :=
  rubi551r30_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule36_fractional_complex : rule36.HoldsF .complex :=
  rubi551r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S5_5_1
