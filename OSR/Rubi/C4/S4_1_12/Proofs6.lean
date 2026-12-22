module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_12.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule75_v2fractional_real : CRule.HoldsFX rule75.heads rule75 .real :=
  ⟨by simp [Supported, rule75.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule75_v2fractional_complex : CRule.HoldsFX rule75.heads rule75 .complex :=
  ⟨by simp [Supported, rule75.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule76_v2fractional_real : CRule.HoldsFX rule76.heads rule76 .real :=
  ⟨by simp [Supported, rule76.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule76_v2fractional_complex : CRule.HoldsFX rule76.heads rule76 .complex :=
  ⟨by simp [Supported, rule76.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S4_1_12
