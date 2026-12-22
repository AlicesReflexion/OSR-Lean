module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_12.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule79_v2fractional_real : CRule.HoldsFX rule79.heads rule79 .real :=
  ⟨by simp [Supported, rule79.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule79_v2fractional_complex : CRule.HoldsFX rule79.heads rule79 .complex :=
  ⟨by simp [Supported, rule79.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule80_v2fractional_real : CRule.HoldsFX rule80.heads rule80 .real :=
  ⟨by simp [Supported, rule80.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule80_v2fractional_complex : CRule.HoldsFX rule80.heads rule80 .complex :=
  ⟨by simp [Supported, rule80.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S4_1_12
