module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_2_4
