module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_5_10.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.5.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_5_10

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule1_fractional_real : rule1.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule2_fractional_real : rule2.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S6_5_10
