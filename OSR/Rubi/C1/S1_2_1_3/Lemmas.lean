module

public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.RecLin

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem real_add_powers (u m n : ℝ) (hm : PowerExt.real.powDefined u m)
    (hn : PowerExt.real.powDefined u n) : PowerExt.real.powDefined u (m + n) ∧
    PowerExt.real.pow u (m + n) = PowerExt.real.pow u m * PowerExt.real.pow u n := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, Real.rpow_add hu m n⟩
  obtain ⟨h0, j, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, k, rfl⟩ := hn.resolve_left hu
  exact ⟨Or.inr ⟨h0, j + k, by push_cast; rfl⟩,
    by rw [← Int.cast_add, PowerCalc.real.pow_int, PowerCalc.real.pow_int, PowerCalc.real.pow_int, zpow_add₀ h0]⟩

end

end OSR.Rubi.S1_2_1_3
