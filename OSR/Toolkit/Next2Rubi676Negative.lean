module

public import OSR.Calculus
public import OSR.Handoff.Next2Rubi676Support
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C6.S6_7_6.Proofs1_2
public import OSR.Rubi.C6.S6_7_6.Proofs1_5
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Next2Rubi676Witness

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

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

end OSR.Toolkit
