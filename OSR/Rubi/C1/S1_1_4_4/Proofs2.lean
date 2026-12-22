module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_4_4.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_4_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_4_4
