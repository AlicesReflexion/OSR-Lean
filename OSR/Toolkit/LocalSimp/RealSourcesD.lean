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
set_option maxErrors 400

theorem realSourcesD_intAtN8 : intValue? (-8 : ℝ) = some (-8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtN7 : intValue? (-7 : ℝ) = some (-7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtN6 : intValue? (-6 : ℝ) = some (-6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtN5 : intValue? (-5 : ℝ) = some (-5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtN4 : intValue? (-4 : ℝ) = some (-4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtN3 : intValue? (-3 : ℝ) = some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtN2 : intValue? (-2 : ℝ) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtN1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP0 : intValue? (0 : ℝ) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP1 : intValue? (1 : ℝ) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP3 : intValue? (3 : ℝ) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP4 : intValue? (4 : ℝ) = some (4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP5 : intValue? (5 : ℝ) = some (5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP6 : intValue? (6 : ℝ) = some (6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP7 : intValue? (7 : ℝ) = some (7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP8 : intValue? (8 : ℝ) = some (8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_intAtP9 : intValue? (9 : ℝ) = some (9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesD_sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

theorem realSourcesD_cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

end

section
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.realSourcesD_sin_one_pos,_root_.OSR.Toolkit.realSourcesD_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)

theorem sqrt_sin_one_ne : √(Real.sin 1) ≠ 0 :=
  (Real.sqrt_pos.mpr realSourcesD_sin_one_pos).ne'

theorem sqrt_cot_ne : √(Real.pi/6 * (Real.cos 1 / Real.sin 1)) ≠ 0 :=
  (Real.sqrt_pos.mpr (mul_pos (by positivity) (div_pos realSourcesD_cos_one_pos realSourcesD_sin_one_pos))).ne'

end

end OSR.Toolkit
