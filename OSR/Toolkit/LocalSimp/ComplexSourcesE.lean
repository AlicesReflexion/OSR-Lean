module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.ComplexSourcesE
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem complexSourcesE_intAtN14 : intValue? (-14 : ℂ) = some (-14 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN13 : intValue? (-13 : ℂ) = some (-13 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN12 : intValue? (-12 : ℂ) = some (-12 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN11 : intValue? (-11 : ℂ) = some (-11 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN10 : intValue? (-10 : ℂ) = some (-10 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN9 : intValue? (-9 : ℂ) = some (-9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN8 : intValue? (-8 : ℂ) = some (-8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN7 : intValue? (-7 : ℂ) = some (-7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN6 : intValue? (-6 : ℂ) = some (-6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN5 : intValue? (-5 : ℂ) = some (-5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN4 : intValue? (-4 : ℂ) = some (-4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN3 : intValue? (-3 : ℂ) = some (-3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN2 : intValue? (-2 : ℂ) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtN1 : intValue? (-1 : ℂ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP0 : intValue? (0 : ℂ) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP1 : intValue? (1 : ℂ) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP2 : intValue? (2 : ℂ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP3 : intValue? (3 : ℂ) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP4 : intValue? (4 : ℂ) = some (4 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP5 : intValue? (5 : ℂ) = some (5 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP6 : intValue? (6 : ℂ) = some (6 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP7 : intValue? (7 : ℂ) = some (7 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP8 : intValue? (8 : ℂ) = some (8 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP9 : intValue? (9 : ℂ) = some (9 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP10 : intValue? (10 : ℂ) = some (10 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP11 : intValue? (11 : ℂ) = some (11 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP12 : intValue? (12 : ℂ) = some (12 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP13 : intValue? (13 : ℂ) = some (13 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem complexSourcesE_intAtP14 : intValue? (14 : ℂ) = some (14 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem sin1_2 : Complex.sin (1/2) ≠ 0 := by
  have h : 0 < Real.sin (1/2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin ((1/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem sin1_1 : Complex.sin 1 ≠ 0 := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin (1:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem sin3_2 : Complex.sin (3/2) ≠ 0 := by
  have h : 0 < Real.sin (3/2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin ((3/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem sin2_1 : Complex.sin 2 ≠ 0 := by
  have h : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin (2:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem sin3_1 : Complex.sin 3 ≠ 0 := by
  have h : 0 < Real.sin 3 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin (3:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem cos1_2 : Complex.cos (1/2) ≠ 0 := by
  have h : 0 < Real.cos (1/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos ((1/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem cos1_1 : Complex.cos 1 ≠ 0 := by
  have h : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos (1:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem cos3_2 : Complex.cos (3/2) ≠ 0 := by
  have h : 0 < Real.cos (3/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos ((3/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem cos2_1 : Complex.cos 2 ≠ 0 := by
  have h : Real.cos 2 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_cos (2:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne

theorem cos3_1 : Complex.cos 3 ≠ 0 := by
  have h : Real.cos 3 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_cos (3:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne

theorem logThree : Complex.log 3 ≠ 0 := by
  intro h
  have hh := congrArg Complex.exp h
  rw [Complex.exp_log (by norm_num), Complex.exp_zero] at hh
  norm_num at hh

end

section
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])

theorem complexSourcesE_add_sin_one_ne : (1:ℂ) + Complex.sin 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.sin 1 := by linarith [complexSourcesE_sin_one_pos]
  have e := Complex.ofReal_sin 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complexSourcesE_add_cos_one_ne : (1:ℂ) + Complex.cos 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.cos 1 := by linarith [complexSourcesE_cos_one_pos]
  have e := Complex.ofReal_cos 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complexSourcesE_add_sinh_one_ne : (1:ℂ) + Complex.sinh 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.sinh 1 := by linarith [Real.sinh_pos_iff.mpr (zero_lt_one : (0:ℝ) < 1)]
  have e := Complex.ofReal_sinh 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

theorem complexSourcesE_add_cosh_one_ne : (1:ℂ) + Complex.cosh 1 ≠ 0 := by
  have pos : 0 < (1:ℝ) + Real.cosh 1 := by linarith [Real.cosh_pos (1:ℝ)]
  have e := Complex.ofReal_cosh 1
  norm_num only [Complex.ofReal_one] at e
  rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact_mod_cast pos.ne'

end

end OSR.Toolkit
