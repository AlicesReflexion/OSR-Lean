module

public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.General
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Toolkit.InverseHyperbolicSamples

@[expose] public section
noncomputable section

/-! # Section 7.2.4: lemmas about its own rules

The subject: where rule 8 applies, and sample points for the corrected rules 3, 4, 6, and 19.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem acoshLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) Rubi.S7_2_4.rule8.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.S7_2_4.rule8.conditions[1]! ∈ Rubi.S7_2_4.rule8.conditions by simp [Rubi.S7_2_4.rule8])
  norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact lp52HyperBoundaries_shifted _ hj hk

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem acoshLogWeight_witness :
    (∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" u) Rubi.S7_2_4.rule8.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" 2) Rubi.S7_2_4.rule8.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.le,pos.ne']
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two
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

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r4Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r4Nondeg (Rubi.S7_1_4.sample (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r4Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r4Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r6Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r6Nondeg (Rubi.S7_1_4.sample (-3) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [rubi724r6Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r6Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r19Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r19Nondeg (Rubi.S7_1_4.sample (-2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r19Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r19Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

end OSR.Toolkit
