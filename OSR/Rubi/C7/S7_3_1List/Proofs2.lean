module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C7.S7_3_1List.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_1List

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem listRule178_v2fractional_real : CRule.HoldsFX listRule178.heads listRule178 .real :=
  ⟨by simp [Supported, listRule178.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule178_v2fractional_complex : CRule.HoldsFX listRule178.heads listRule178 .complex :=
  ⟨by simp [Supported, listRule178.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule179_v2fractional_real : CRule.HoldsFX listRule179.heads listRule179 .real :=
  ⟨by simp [Supported, listRule179.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule179_v2fractional_complex : CRule.HoldsFX listRule179.heads listRule179 .complex :=
  ⟨by simp [Supported, listRule179.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S7_3_1List
