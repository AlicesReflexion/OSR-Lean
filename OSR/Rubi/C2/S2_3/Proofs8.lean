module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule28_v2fractional_real : CRule.HoldsFX listRule28.heads listRule28 .real :=
  ⟨by simp [Supported, listRule28.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule28_v2fractional_complex : CRule.HoldsFX listRule28.heads listRule28 .complex :=
  ⟨by simp [Supported, listRule28.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S2_3
