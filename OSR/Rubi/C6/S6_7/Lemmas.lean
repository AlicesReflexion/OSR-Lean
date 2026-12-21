module

public import OSR.IntegrationFindings
public import OSR.Toolkit.LocalSimp.Lp37AlgebraHyper
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.7: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7

section
attribute [local simp] _root_.OSR.Toolkit.lp37AlgebraHyper_z2 _root_.OSR.Toolkit.lp37AlgebraHyper_z1 _root_.OSR.Toolkit.lp37AlgebraHyper_z0 _root_.OSR.Toolkit.lp37AlgebraHyper_m1
open OSR OSR.Calculus Filter Topology

theorem hcos : Complex.cosh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = 0 := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.cosh_mul_I, Complex.cos_pi_div_two]

end

end OSR.Rubi.S6_7
