module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem section7_1_3StatedArcsinh_not_int_three_halves (k : ℤ) : (3 * 2⁻¹ : ℝ) ≠ k := by
  intro h
  have h3 : (3 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * k)
  omega

end

end OSR.Toolkit
