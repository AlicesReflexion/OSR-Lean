module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C3.S3_1_3.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S3_1_3
