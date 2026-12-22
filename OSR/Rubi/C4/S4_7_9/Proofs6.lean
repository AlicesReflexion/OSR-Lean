module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_9.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  ⟨by simp [Supported, rule55.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  ⟨by simp [Supported, rule56.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule60_v2fractional_real : CRule.HoldsFX rule60.heads rule60 .real :=
  ⟨by simp [Supported, rule60.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  ⟨by simp [Supported, rule60.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S4_7_9
