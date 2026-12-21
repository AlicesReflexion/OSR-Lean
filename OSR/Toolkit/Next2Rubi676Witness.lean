module

public import OSR.Calculus
public import OSR.Handoff.Next2Rubi676Support
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C6.S6_7_6.Proofs1_2
public import OSR.Rubi.C6.S6_7_6.Proofs1_5
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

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

theorem rubi676r7Nondeg_pole : ¬ Defined Interp.real (Function.update (next2Rubi676Witness_sample false) "x" (-1)) Rubi.S6_7_6.rule7_nondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [Rubi.S6_7_6.rule7_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2]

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

theorem rubi676r9Nondeg_pole : ¬ Defined Interp.real (Function.update (next2Rubi676Witness_sample false) "x" (-1)) Rubi.S6_7_6.rule9_nondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [Rubi.S6_7_6.rule9_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2]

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

theorem rubi676r19Nondeg_pole : ¬ Defined Interp.real (Function.update (next2Rubi676Witness_sample true) "x" (-1)) Rubi.S6_7_6.rule22_nondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [Rubi.S6_7_6.rule22_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2]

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

theorem rubi676r21Nondeg_pole : ¬ Defined Interp.real (Function.update (next2Rubi676Witness_sample true) "x" (-1)) Rubi.S6_7_6.rule24_nondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  norm_num [Rubi.S6_7_6.rule24_nondegenerate, Defined, eval, Interp.real, next2Rubi676Witness_sample, i1, i2]

end

end OSR.Toolkit
