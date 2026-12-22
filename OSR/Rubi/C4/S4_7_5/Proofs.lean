module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_5.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule82_v2fractional_real : CRule.HoldsFX rule82.heads rule82 .real :=
  ⟨by simp [Supported, rule82.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex :=
  ⟨by simp [Supported, rule82.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule85_v2fractional_real : CRule.HoldsFX rule85.heads rule85 .real :=
  ⟨by simp [Supported, rule85.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule85_v2fractional_complex : CRule.HoldsFX rule85.heads rule85 .complex :=
  ⟨by simp [Supported, rule85.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S4_7_5
