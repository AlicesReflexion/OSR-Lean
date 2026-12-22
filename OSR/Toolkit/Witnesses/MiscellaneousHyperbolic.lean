module

public import OSR.Rubi.C6.S6_7_6.Proofs1_2
public import OSR.Rubi.C6.S6_7_6.Proofs1_5
public import OSR.Rubi.C6.S6_7_8.Proofs1
public import OSR.Rubi.C6.S6_7_9.Proofs3
public import OSR.Toolkit.Witnesses.General

@[expose] public section
noncomputable section

/-! Checks of rules (miscellaneous hyperbolic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Includes a zero of the affine factor at the evaluation point (m=1). -/
def next2Rubi676Witness_sample (high : Bool) (s : String) : ℝ :=
  if s = (if high then "e" else "c") then 0 else 1

def next2Rubi676Witness_Admits (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ g ∈ r.conditions, g.Holds Interp.real env) ∧
  ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update env "x" v) r.body

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem rubi676r6Nondeg_admissible : next2Rubi676Witness_Admits Rubi.S6_7_6.rule6_nondegenerate (next2Rubi676Witness_sample false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.S6_7_6.rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.S6_7_6.rule6_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2,h])

theorem rubi676r7Nondeg_admissible : next2Rubi676Witness_Admits Rubi.S6_7_6.rule7_nondegenerate (next2Rubi676Witness_sample false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.S6_7_6.rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.S6_7_6.rule7_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2,h])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi676r7Nondeg_pole : ¬ Defined Interp.real (Function.update (next2Rubi676Witness_sample false) "x" (-1)) Rubi.S6_7_6.rule7_nondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [Rubi.S6_7_6.rule7_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem rubi676r8Nondeg_admissible : next2Rubi676Witness_Admits Rubi.S6_7_6.rule8_nondegenerate (next2Rubi676Witness_sample false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.S6_7_6.rule8_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.S6_7_6.rule8_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2,h])

theorem rubi676r9Nondeg_admissible : next2Rubi676Witness_Admits Rubi.S6_7_6.rule9_nondegenerate (next2Rubi676Witness_sample false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.S6_7_6.rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.S6_7_6.rule9_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2,h])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi676r9Nondeg_pole : ¬ Defined Interp.real (Function.update (next2Rubi676Witness_sample false) "x" (-1)) Rubi.S6_7_6.rule9_nondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [Rubi.S6_7_6.rule9_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem rubi676r18Nondeg_admissible : next2Rubi676Witness_Admits Rubi.S6_7_6.rule21_nondegenerate (next2Rubi676Witness_sample true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.S6_7_6.rule21_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.S6_7_6.rule21_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2,h])

theorem rubi676r19Nondeg_admissible : next2Rubi676Witness_Admits Rubi.S6_7_6.rule22_nondegenerate (next2Rubi676Witness_sample true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.S6_7_6.rule22_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.S6_7_6.rule22_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2,h])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi676r19Nondeg_pole : ¬ Defined Interp.real (Function.update (next2Rubi676Witness_sample true) "x" (-1)) Rubi.S6_7_6.rule22_nondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [Rubi.S6_7_6.rule22_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem rubi676r20Nondeg_admissible : next2Rubi676Witness_Admits Rubi.S6_7_6.rule23_nondegenerate (next2Rubi676Witness_sample true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.S6_7_6.rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.S6_7_6.rule23_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2,h])

theorem rubi676r21Nondeg_admissible : next2Rubi676Witness_Admits Rubi.S6_7_6.rule24_nondegenerate (next2Rubi676Witness_sample true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.S6_7_6.rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.S6_7_6.rule24_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2,h])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi676r21Nondeg_pole : ¬ Defined Interp.real (Function.update (next2Rubi676Witness_sample true) "x" (-1)) Rubi.S6_7_6.rule24_nondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [Rubi.S6_7_6.rule24_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2]

/-- A negative exponent tests the source's nonzero-base obligation. -/
def negativeSample (high : Bool) (s : String) : ℝ :=
  if s="n" then -2 else next2Rubi676Witness_sample high s

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "finishPos" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> first | positivity | (repeat' apply And.intro <;> positivity)))

theorem rubi676r6Nondeg_negative_sample :
    next2Rubi676Witness_Admits Rubi.S6_7_6.rule6_nondegenerate (negativeSample false) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample false) "x" 1) Rubi.S6_7_6.rule6_nondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.S6_7_6.rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.S6_7_6.rule6_nondegenerate, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.S6_7_6.rule6_nondegenerate, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r7Nondeg_negative_sample :
    next2Rubi676Witness_Admits Rubi.S6_7_6.rule7_nondegenerate (negativeSample false) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample false) "x" 1) Rubi.S6_7_6.rule7_nondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.S6_7_6.rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.S6_7_6.rule7_nondegenerate, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.S6_7_6.rule7_nondegenerate, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r8Nondeg_negative_sample :
    next2Rubi676Witness_Admits Rubi.S6_7_6.rule8_nondegenerate (negativeSample false) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample false) "x" 1) Rubi.S6_7_6.rule8_nondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.S6_7_6.rule8_nondegenerate, Cond.Holds, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.S6_7_6.rule8_nondegenerate, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.S6_7_6.rule8_nondegenerate, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r9Nondeg_negative_sample :
    next2Rubi676Witness_Admits Rubi.S6_7_6.rule9_nondegenerate (negativeSample false) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample false) "x" 1) Rubi.S6_7_6.rule9_nondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.S6_7_6.rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.S6_7_6.rule9_nondegenerate, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.S6_7_6.rule9_nondegenerate, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r18Nondeg_negative_sample :
    next2Rubi676Witness_Admits Rubi.S6_7_6.rule21_nondegenerate (negativeSample true) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample true) "x" 1) Rubi.S6_7_6.rule21_nondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.S6_7_6.rule21_nondegenerate, Cond.Holds, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.S6_7_6.rule21_nondegenerate, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.S6_7_6.rule21_nondegenerate, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r19Nondeg_negative_sample :
    next2Rubi676Witness_Admits Rubi.S6_7_6.rule22_nondegenerate (negativeSample true) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample true) "x" 1) Rubi.S6_7_6.rule22_nondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.S6_7_6.rule22_nondegenerate, Cond.Holds, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.S6_7_6.rule22_nondegenerate, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.S6_7_6.rule22_nondegenerate, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r20Nondeg_negative_sample :
    next2Rubi676Witness_Admits Rubi.S6_7_6.rule23_nondegenerate (negativeSample true) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample true) "x" 1) Rubi.S6_7_6.rule23_nondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.S6_7_6.rule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.S6_7_6.rule23_nondegenerate, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.S6_7_6.rule23_nondegenerate, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

theorem rubi676r21Nondeg_negative_sample :
    next2Rubi676Witness_Admits Rubi.S6_7_6.rule24_nondegenerate (negativeSample true) 1 ∧
    0 < eval Interp.real (Function.update (negativeSample true) "x" 1) Rubi.S6_7_6.rule24_nondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.S6_7_6.rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.S6_7_6.rule24_nondegenerate, Defined, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.S6_7_6.rule24_nondegenerate, eval, Interp.real, negativeSample, next2Rubi676Witness_sample, im2, i1, i2, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "closeWitness" : tactic =>
  `(tactic| first | assumption | positivity | (repeat' apply And.intro <;> positivity) | norm_num)
local macro "verifyWitness" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> closeWitness))

theorem rubi678r13Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real rubi678r13Nondeg := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi678r13Nondeg_admissible_complex : nextMiscWitnesses_Admissible Interp.complex rubi678r13Nondeg := by
  let env : String → ℂ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2, hw, hu]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "closeWitness" : tactic =>
  `(tactic| first | assumption | positivity | (repeat' apply And.intro <;> positivity) | norm_num)
local macro "verifyWitness" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> closeWitness))

theorem rubi678r14Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real rubi678r14Nondeg := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi678r14Nondeg_admissible_complex : nextMiscWitnesses_Admissible Interp.complex rubi678r14Nondeg := by
  let env : String → ℂ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2, hw, hu]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "closeWitness" : tactic =>
  `(tactic| first | assumption | positivity | (repeat' apply And.intro <;> positivity) | norm_num)
local macro "verifyWitness" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> closeWitness))

theorem rubi678r15Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S6_7_8.rule17_nondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" then (1) else if s = "p" then (2) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S6_7_8.rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S6_7_8.rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi678r16Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S6_7_8.rule18_nondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" then (1) else if s = "p" then (2) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S6_7_8.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S6_7_8.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi678r13IntegerRate_real : Rubi.S6_7_8.rule15_nondegenerate_proposal.Holds .real := by
  intro env hc
  exact Rubi.S6_7_8.rule15_nondegenerate_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

theorem rubi678r14IntegerRate_real : Rubi.S6_7_8.rule16_nondegenerate_proposal.Holds .real := by
  intro env hc
  exact Rubi.S6_7_8.rule16_nondegenerate_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

theorem rubi678r13BranchSafe_real : Rubi.S6_7_8.rubi678r13BranchSafe.Holds .real := by
  intro env hc
  exact Rubi.S6_7_8.rule15_nondegenerate_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

theorem rubi678r14BranchSafe_real : Rubi.S6_7_8.rubi678r14BranchSafe.Holds .real := by
  intro env hc
  exact Rubi.S6_7_8.rule16_nondegenerate_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p679r51real : String → ℝ
  | "a" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi679r51Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S6_7_9.rule51_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p679r51real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S6_7_9.rule51_nondegenerate,Rubi.S6_7_9.rule51_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S6_7_9.rule51_nondegenerate, Rubi.S6_7_9.rule51_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p679r51real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [Rubi.S6_7_9.rule51_nondegenerate, Rubi.S6_7_9.rule51_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p679r51real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p679r52real : String → ℝ
  | "a" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem rubi679r52Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S6_7_9.rule52_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p679r52real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S6_7_9.rule52_nondegenerate,Rubi.S6_7_9.rule52_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S6_7_9.rule52_nondegenerate, Rubi.S6_7_9.rule52_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p679r52real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [Rubi.S6_7_9.rule52_nondegenerate, Rubi.S6_7_9.rule52_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p679r52real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

end OSR.Toolkit
