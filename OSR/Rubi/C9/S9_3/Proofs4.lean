module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_3.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule64_v2fractional_real : CRule.HoldsFX rule64.heads rule64 .real :=
  ⟨by simp [Supported, rule64.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex :=
  ⟨by simp [Supported, rule64.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S9_3
