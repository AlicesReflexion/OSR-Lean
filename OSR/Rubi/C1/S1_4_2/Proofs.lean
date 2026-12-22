module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule13_fractional_real : rule13.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule14_fractional_real : rule14.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule15_fractional_real : rule15.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule16_fractional_real : rule16.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S1_4_2
