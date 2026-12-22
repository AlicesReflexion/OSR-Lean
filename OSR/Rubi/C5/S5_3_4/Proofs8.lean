module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C5.S5_3_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule162_v2fractional_real : CRule.HoldsFX rule162.heads rule162 .real :=
  ⟨by simp [Supported, rule162.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule162_v2fractional_complex : CRule.HoldsFX rule162.heads rule162 .complex :=
  ⟨by simp [Supported, rule162.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S5_3_4
