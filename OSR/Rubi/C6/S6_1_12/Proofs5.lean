module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_1_12.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  ⟨by simp [Supported, rule65.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  ⟨by simp [Supported, rule66.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S6_1_12
