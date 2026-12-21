module

public import OSR.Calculus
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_1_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_5

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #20: rewriting as the same integral. -/
theorem rubi715r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions
      rule32.body rule32.result
      rule32.integrals := by
  intro env _ t hF
  simp [rule32, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule32_fractional_real : rule32.HoldsF .real :=
  rubi715r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule32_fractional_complex : rule32.HoldsF .complex :=
  rubi715r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S7_1_5
