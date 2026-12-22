module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_7.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨by simp [Supported, rule54.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  ⟨by simp [Supported, rule55.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule69_v2fractional_real : CRule.HoldsFX rule69.heads rule69 .real :=
  ⟨by simp [Supported, rule69.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule69_v2fractional_complex : CRule.HoldsFX rule69.heads rule69 .complex :=
  ⟨by simp [Supported, rule69.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S4_1_7
