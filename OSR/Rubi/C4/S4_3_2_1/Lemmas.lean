module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Tangent

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_2_1

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Toolkit.crossSum
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem iv_m2 : ∃ n, intValue? (-2 : ℂ) = some n := Toolkit.section4_3_iv _ (-2) (by norm_num)

theorem iv_nonneg : ∃ n, intValue? (2 : ℂ) = some n ∧ 0 ≤ n :=
  ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩

end

end OSR.Rubi.S4_3_2_1
