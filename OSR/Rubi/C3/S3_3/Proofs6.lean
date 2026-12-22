module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C3.S3_3.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S3_3
