module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import OSR.Rubi.C7.S7_2_2.Proofs
public import OSR.Rubi.C7.S7_2_3.Proofs
public import OSR.Rubi.C7.S7_2_4.Proofs2
public import OSR.Rubi.C7.S7_2_6.Proofs1
public import OSR.Toolkit.Witnesses.InverseHyperbolic
public import OSR.Rubi.C7.S7_2_4.RuleLemmas
public import OSR.Toolkit.Witnesses.SampleValues
public import OSR.Toolkit.Witnesses.Applies

@[expose] public section
noncomputable section

/-! Checks of rules (inverse hyperbolic cosine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem acoshLogWeight_parameters (env:String→ℝ) (gs:∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) Rubi.S7_2_4.rule8.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.S7_2_4.rule8.conditions[1]! ∈ Rubi.S7_2_4.rule8.conditions by simp [Rubi.S7_2_4.rule8])
  have g2:=gs _ (show Rubi.S7_2_4.rule8.conditions[2]! ∈ Rubi.S7_2_4.rule8.conditions by simp [Rubi.S7_2_4.rule8])
  norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem acoshLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S7_2_4.rule8.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_2_4.rule8.body≠0 := ⟨_,2,acoshLogWeight_witness⟩

theorem acoshLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.S7_2_4.rule8.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) Rubi.S7_2_4.rule8.body) :
    ¬ ({Rubi.S7_2_4.rule8 with conditions:=Rubi.S7_2_4.rule8.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.S7_2_4.rule8.integrals[0]!∈Rubi.S7_2_4.rule8.integrals by simp [Rubi.S7_2_4.rule8])
  exact acoshLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem acoshWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈Rubi.S7_2_4.rule13.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) Rubi.S7_2_4.rule13.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.S7_2_4.rule13,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem acoshWeightedRoot_witness :
    (∀ g∈Rubi.S7_2_4.rule13.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" u) Rubi.S7_2_4.rule13.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" 2) Rubi.S7_2_4.rule13.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S7_2_4.rule13,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [Rubi.S7_2_4.rule13,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.le,pos.ne'] ; simpa [abs_of_pos pos] using lo.le
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [Rubi.S7_2_4.rule13,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

end

section
open OSR OSR.Calculus Filter Topology

theorem acoshWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S7_2_4.rule13.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S7_2_4.rule13.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_2_4.rule13.body≠0 := ⟨_,2,acoshWeightedRoot_witness⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_three
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi722r5Nondeg_admissible : next2Samples_Admissible Rubi.S7_2_2.rule5_nondegenerate (param (2) (-3)) (2) := by
  constructor
  · intro h hh
    simp only [Rubi.S7_2_2.rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, param]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have hA := Real.arcosh_nonneg hw.le
    atSample [Rubi.S7_2_2.rule5_nondegenerate, Defined, eval, Interp.real, param]
    exact ⟨hw.le, by positivity⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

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

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi723r18Nondeg_feasible : finalInverseExamples_Feasible Rubi.S7_2_3.rule20_nondegenerate (inverseSample (1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.S7_2_3.rule20_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S7_2_3.rule20_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_four
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r38Nondeg_feasible : finalInverseExamples_Feasible Rubi.S7_2_4.rule45_nondegenerate (inverseSample (-1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.S7_2_4.rule45_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S7_2_4.rule45_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi726r17Nondeg_feasible : finalInverseExamples_Feasible Rubi.S7_2_6.rule17_nondegenerate (inverseSample (1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.S7_2_6.rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S7_2_6.rule17_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

end OSR.Toolkit
