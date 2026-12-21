module

public import OSR.Calculus
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_2_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_5

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.5 #22: rewriting as the same integral. -/
theorem rubi725r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule34.conditions
      rule34.body rule34.result
      rule34.integrals := by
  intro env _ t hF
  simp [rule34, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule34_fractional_real : rule34.HoldsF .real :=
  rubi725r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule34_fractional_complex : rule34.HoldsF .complex :=
  rubi725r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S7_2_5
