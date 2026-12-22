module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Near `0`, `1 - x⁴ > 0`. -/
theorem near0 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 + -x ^ 4 :=
  ((by fun_prop : Continuous fun x : ℝ => 1 + -x ^ 4).tendsto 0).eventually
    (lt_mem_nhds (by norm_num))

end

end OSR.Rubi.S1_1_3_2
