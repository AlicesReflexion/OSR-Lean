module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S4_1_5
