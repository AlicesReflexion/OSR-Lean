module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C8.S8_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S8_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads, Heads.fresnelS], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads, Heads.fresnelS], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads, Heads.fresnelC], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads, Heads.fresnelC], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads, Heads.fresnelS], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads, Heads.fresnelS], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.fresnelC], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.fresnelC], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads, Heads.fresnelS], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads, Heads.fresnelS], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads, Heads.fresnelC], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads, Heads.fresnelC], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule49_v2fractional_real : CRule.HoldsFX rule49.heads rule49 .real :=
  ⟨by simp [Supported, rule49.heads, Heads.fresnelS], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  ⟨by simp [Supported, rule49.heads, Heads.fresnelS], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads, Heads.fresnelC], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  ⟨by simp [Supported, rule50.heads, Heads.fresnelC], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S8_2
