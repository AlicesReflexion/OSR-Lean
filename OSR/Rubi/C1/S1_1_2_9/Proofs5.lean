module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2_9.Lemmas
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.General
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_9

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #180: rewriting as the same integral. -/
theorem rubi1129r180_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule115.conditions
      rule115.body rule115.result
      rule115.integrals := by
  intro env _ t hF
  simp [rule115, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule115_fractional_real : rule115.HoldsF .real :=
  rubi1129r180_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule115_fractional_complex : rule115.HoldsF .complex :=
  rubi1129r180_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule116_fractional_real : CRule.HoldsF rule116 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule116_fractional_complex : CRule.HoldsF rule116 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

end

end OSR.Rubi.S1_1_2_9
