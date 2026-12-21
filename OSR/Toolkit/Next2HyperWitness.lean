module

public import OSR.Handoff.ReauthRealDerivatives
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C7.S7_1_4.Proofs1
public import OSR.Rubi.C7.S7_2_4.Proofs2
public import OSR.Rule
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.LocalSimp.Next2HyperWitness
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.ivN3 _root_.OSR.Toolkit.ivN2 _root_.OSR.Toolkit.ivN1 _root_.OSR.Toolkit.next2HyperWitness_iv0 _root_.OSR.Toolkit.next2HyperWitness_iv1 _root_.OSR.Toolkit.next2HyperWitness_iv2 _root_.OSR.Toolkit.next2HyperWitness_iv3 _root_.OSR.Toolkit.next2HyperWitness_readHalf _root_.OSR.Toolkit.next2HyperWitness_readNegHalf
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r3Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r3Nondeg (Rubi.S7_1_4.sample (0) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [rubi724r3Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r3Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

theorem rubi724r4Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r4Nondeg (Rubi.S7_1_4.sample (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r4Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r4Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

theorem rubi724r6Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r6Nondeg (Rubi.S7_1_4.sample (-3) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [rubi724r6Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r6Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

theorem rubi724r19Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r19Nondeg (Rubi.S7_1_4.sample (-2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r19Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r19Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

theorem rubi714r17Nondeg_admissible : Rubi.S7_1_4.Admits Rubi.S7_1_4.rule20_nondegenerate (Rubi.S7_1_4.sample (2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.S7_1_4.rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.S7_1_4.rule20_nondegenerate, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

theorem rubi724r42Nondeg_admissible : Rubi.S7_1_4.Admits Rubi.S7_2_4.rule49_nondegenerate (Rubi.S7_1_4.sample (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.S7_2_4.rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.S7_2_4.rule49_nondegenerate, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

theorem rubi724r43Nondeg_admissible : Rubi.S7_1_4.Admits Rubi.S7_2_4.rule50_nondegenerate (Rubi.S7_1_4.sample (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.S7_2_4.rule50_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.S7_2_4.rule50_nondegenerate, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

end OSR.Toolkit
