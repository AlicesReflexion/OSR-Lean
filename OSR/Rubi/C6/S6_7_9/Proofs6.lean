module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_9.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S6_7_9
