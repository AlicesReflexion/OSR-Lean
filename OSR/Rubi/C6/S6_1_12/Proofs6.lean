module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_1_12.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule71_v2fractional_real : CRule.HoldsFX rule71.heads rule71 .real :=
  ⟨by simp [Supported, rule71.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule71_v2fractional_complex : CRule.HoldsFX rule71.heads rule71 .complex :=
  ⟨by simp [Supported, rule71.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by simp [Supported, rule72.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule72_v2fractional_complex : CRule.HoldsFX rule72.heads rule72 .complex :=
  ⟨by simp [Supported, rule72.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S6_1_12
