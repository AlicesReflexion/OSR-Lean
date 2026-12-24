module

public import OSR.Toolkit.MathlibImports
public import OSR.Rubi.C7.S7_3_6.Proofs1
public import OSR.Rubi.C5.S5_3_6.Proofs1
public import OSR.Toolkit.Witnesses.SampleValues
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Toolkit.Witnesses.Applies

@[expose] public section
noncomputable section

/-! Points where the rules with inverse tangent, cotangent, and their hyperbolic forms apply. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem realSamples (r : CRule) (hr : r=Rubi.S5_3_6.rule78 ∨ r=Rubi.S5_3_7.rule12 ∨ r=Rubi.S7_3_6.rule88 ∨ r=Rubi.S7_3_7.rule12) :
    lp54AngleDomains_Active .real r := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using intValue_real_intCast 0
  rcases hr with h|h|h|h <;> subst r <;> refine ⟨lp54AngleDomains_sample, ?_, ?_, ?_⟩ <;>
    first | (filter_upwards with z; norm_num [Rubi.S5_3_6.rule78,Rubi.S5_3_7.rule12,Rubi.S7_3_6.rule88,Rubi.S7_3_7.rule12,Defined,eval,lp54AngleDomains_sample,Interp.real,neg,zero])
          | norm_num [Rubi.S5_3_6.rule78,Rubi.S5_3_7.rule12,Rubi.S7_3_6.rule88,Rubi.S7_3_7.rule12,Defined,eval,lp54AngleDomains_sample,Interp.real,neg,zero]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem sampleActive (r : CRule)
    (hr : r=Rubi.S5_3_6.rule32 ∨ r=Rubi.S7_3_6.rule9_nondegenerate ∨ r=Rubi.S7_3_6.rule36) : lp55AngleWitnesses_Active .real r := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using (intValue?_eq (2:ℝ) 2).2 (by norm_num)
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq ..).2 (by norm_num)
  have neg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)
  refine ⟨Rubi.S5_3_6.setting 1,?_,?_,?_⟩
  · rcases hr with h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,Cond.Holds,eval,Interp.real,two,one]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    rcases hr with h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,eval,Interp.real,neg,two,one,hv]
  · rcases hr with h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,eval,Interp.real,neg,two,one]

end

end OSR.Toolkit
