module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_6.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem listRule5_v2fractional_real : CRule.HoldsFX listRule5.heads listRule5 .real :=
  ⟨by simp [Supported, listRule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  ⟨by simp [Supported, listRule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_2_2_6
