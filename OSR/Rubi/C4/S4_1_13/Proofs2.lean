module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_13.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_13

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule26_fractional_real : rule26.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule27_fractional_real : rule27.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule28_fractional_real : rule28.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S4_1_13
