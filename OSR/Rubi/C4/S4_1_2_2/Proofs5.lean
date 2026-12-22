module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_2_2.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_2_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule94_v2fractional_real : CRule.HoldsFX rule94.heads rule94 .real :=
  ⟨by simp [Supported, rule94.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule94_v2fractional_complex : CRule.HoldsFX rule94.heads rule94 .complex :=
  ⟨by simp [Supported, rule94.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S4_1_2_2
