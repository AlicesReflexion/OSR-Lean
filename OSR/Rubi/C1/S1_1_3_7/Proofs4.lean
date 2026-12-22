module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_7.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_3_7
