module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.ComplexSourcesB
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem complexSourcesB_intAtN14 : intValue? (-14 : ℂ) = some (-14 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN13 : intValue? (-13 : ℂ) = some (-13 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN12 : intValue? (-12 : ℂ) = some (-12 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN11 : intValue? (-11 : ℂ) = some (-11 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN10 : intValue? (-10 : ℂ) = some (-10 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN9 : intValue? (-9 : ℂ) = some (-9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN8 : intValue? (-8 : ℂ) = some (-8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN7 : intValue? (-7 : ℂ) = some (-7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN6 : intValue? (-6 : ℂ) = some (-6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN5 : intValue? (-5 : ℂ) = some (-5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN4 : intValue? (-4 : ℂ) = some (-4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN3 : intValue? (-3 : ℂ) = some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN2 : intValue? (-2 : ℂ) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtN1 : intValue? (-1 : ℂ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP0 : intValue? (0 : ℂ) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP1 : intValue? (1 : ℂ) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP2 : intValue? (2 : ℂ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP3 : intValue? (3 : ℂ) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP4 : intValue? (4 : ℂ) = some (4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP5 : intValue? (5 : ℂ) = some (5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP6 : intValue? (6 : ℂ) = some (6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP7 : intValue? (7 : ℂ) = some (7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP8 : intValue? (8 : ℂ) = some (8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP9 : intValue? (9 : ℂ) = some (9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP10 : intValue? (10 : ℂ) = some (10 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP11 : intValue? (11 : ℂ) = some (11 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP12 : intValue? (12 : ℂ) = some (12 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP13 : intValue? (13 : ℂ) = some (13 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesB_intAtP14 : intValue? (14 : ℂ) = some (14 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

theorem complexSourcesB_add_sin_one_ne : (1:ℂ) + Complex.sin 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.sin 1 := by linarith [complexSourcesB_sin_one_pos]
  have e := Complex.ofReal_sin 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complexSourcesB_add_cos_one_ne : (1:ℂ) + Complex.cos 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.cos 1 := by linarith [complexSourcesB_cos_one_pos]
  have e := Complex.ofReal_cos 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complexSourcesB_add_sinh_one_ne : (1:ℂ) + Complex.sinh 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.sinh 1 := by linarith [Real.sinh_pos_iff.mpr (zero_lt_one : (0:ℝ) < 1)]
  have e := Complex.ofReal_sinh 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complexSourcesB_add_cosh_one_ne : (1:ℂ) + Complex.cosh 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.cosh 1 := by linarith [Real.cosh_pos (1:ℝ)]
  have e := Complex.ofReal_cosh 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

end

end OSR.Toolkit
