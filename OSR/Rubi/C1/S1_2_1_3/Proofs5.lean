module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

omit [CharZero 𝕜] in
theorem rubi1213r174_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule114.conditions rule114.body
      rule114.result rule114.integrals := by
  intro env _ t source
  simpa [rule114, DefinedF, evalF, recEnv] using source

theorem rule114_fractional_real : rule114.HoldsF .real :=
  rubi1213r174_holdsF Interp.real PowerExt.real

theorem rule114_fractional_complex : rule114.HoldsF .complex :=
  rubi1213r174_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r174_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule114.conditions rule114.body
      rule114.result rule114.integrals := by
  intro env _ t source
  simpa [rule114, Defined, eval, recEnv] using source

theorem rule114_real : rule114.Holds .real :=
  rubi1213r174_holds Interp.real

theorem rule114_complex : rule114.Holds .complex :=
  rubi1213r174_holds Interp.complex

omit [CharZero 𝕜] in
theorem rubi1213r177_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule117.conditions rule117.body
      rule117.result rule117.integrals := by
  intro env _ t source
  simpa [rule117, DefinedF, evalF, recEnv] using source

theorem rule117_fractional_real : rule117.HoldsF .real :=
  rubi1213r177_holdsF Interp.real PowerExt.real

theorem rule117_fractional_complex : rule117.HoldsF .complex :=
  rubi1213r177_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r177_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule117.conditions rule117.body
      rule117.result rule117.integrals := by
  intro env _ t source
  simpa [rule117, Defined, eval, recEnv] using source

theorem rule117_real : rule117.Holds .real :=
  rubi1213r177_holds Interp.real

theorem rule117_complex : rule117.Holds .complex :=
  rubi1213r177_holds Interp.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule118_fractional_real : CRule.HoldsF rule118 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule118_fractional_complex : CRule.HoldsF rule118 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_2_1_3
