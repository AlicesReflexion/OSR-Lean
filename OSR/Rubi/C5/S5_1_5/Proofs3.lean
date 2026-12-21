module

public import OSR.Calculus
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_1_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_5

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #39: rewriting as the same integral. -/
theorem rubi515r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions
      rule63.body rule63.result
      rule63.integrals := by
  intro env _ t hF
  simp [rule63, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule63_fractional_real : rule63.HoldsF .real :=
  rubi515r39_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule63_fractional_complex : rule63.HoldsF .complex :=
  rubi515r39_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #40: rewriting as the same integral. -/
theorem rubi515r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule64.conditions
      rule64.body rule64.result
      rule64.integrals := by
  intro env _ t hF
  simp [rule64, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule64_fractional_real : rule64.HoldsF .real :=
  rubi515r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule64_fractional_complex : rule64.HoldsF .complex :=
  rubi515r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S5_1_5
