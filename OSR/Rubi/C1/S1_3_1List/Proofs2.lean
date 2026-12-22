module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_3_1List.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_1List

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem listRule2_v2fractional_real : CRule.HoldsFX listRule2.heads listRule2 .real :=
  ⟨by simp [Supported, listRule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule2_v2fractional_complex : CRule.HoldsFX listRule2.heads listRule2 .complex :=
  ⟨by simp [Supported, listRule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_3_1List
