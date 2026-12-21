module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp41HyperSamples_readOne : intValue? (1:ℝ)=some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem lp41HyperSamples_readMinus : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp41HyperSamples_readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem tanh_one : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  positivity

theorem sinh_one : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'

theorem coth_one : Fn.coth 1 ≠ 0 := by simp [Fn.coth,tanh_one]

theorem cos_at : Real.cos (Real.arctan 2) ≠ 0 := (Real.cos_arctan_pos 2).ne'

theorem sin_at : Real.sin (Real.arctan (1/2)) ≠ 0 := by
  rw [Real.sin_arctan]
  positivity

theorem cot_at : Real.cot (Real.arctan (1/2)) = 2 := by
  rw [show ∀ z, Real.cot z = (Real.tan z)⁻¹ from fun z => by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,inv_div],Real.tan_arctan]
  norm_num

end

end OSR.Toolkit
