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

theorem realSourcesA_intAtN8 : intValue? (-8 : ℝ) = some (-8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtN7 : intValue? (-7 : ℝ) = some (-7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtN6 : intValue? (-6 : ℝ) = some (-6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtN5 : intValue? (-5 : ℝ) = some (-5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtN4 : intValue? (-4 : ℝ) = some (-4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtN3 : intValue? (-3 : ℝ) = some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtN2 : intValue? (-2 : ℝ) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtN1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP0 : intValue? (0 : ℝ) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP1 : intValue? (1 : ℝ) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP3 : intValue? (3 : ℝ) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP4 : intValue? (4 : ℝ) = some (4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP5 : intValue? (5 : ℝ) = some (5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP6 : intValue? (6 : ℝ) = some (6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP7 : intValue? (7 : ℝ) = some (7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP8 : intValue? (8 : ℝ) = some (8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem realSourcesA_intAtP9 : intValue? (9 : ℝ) = some (9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
