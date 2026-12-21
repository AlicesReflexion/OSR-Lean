module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_7

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.7 #16: rewriting as the same integral. -/
theorem rubi457r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env _ t hF
  simp [rule31, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule31_fractional_real : rule31.HoldsF .real :=
  rubi457r16_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule31_fractional_complex : rule31.HoldsF .complex :=
  rubi457r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S4_5_7
