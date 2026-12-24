module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import OSR.Rubi.C7.S7_1_2.Proofs
public import OSR.Rubi.C7.S7_1_4.Proofs1
public import OSR.Toolkit.Witnesses.InverseHyperbolic
public import OSR.Toolkit.Witnesses.SampleValues
public import OSR.Toolkit.Witnesses.Applies

@[expose] public section
noncomputable section

/-! Checks of rules (inverse hyperbolic sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem asinhLogWeight_parameters (env:String→ℝ) (gs:∀ g∈Rubi.S7_1_4.rule5.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined Interp.real (Function.update env "x" t) Rubi.S7_1_4.rule5.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.S7_1_4.rule5.conditions[1]! ∈ Rubi.S7_1_4.rule5.conditions by simp [Rubi.S7_1_4.rule5])
  have g2:=gs _ (show Rubi.S7_1_4.rule5.conditions[2]! ∈ Rubi.S7_1_4.rule5.conditions by simp [Rubi.S7_1_4.rule5])
  norm_num [Rubi.S7_1_4.rule5,Defined,eval,Interp.real,Cond.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem asinhLogWeight_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S7_1_4.rule5.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S7_1_4.rule5.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_1_4.rule5.body≠0 := ⟨_,(1/2),asinhLogWeight_witness⟩

theorem asinhLogWeight_no_guard_repair (extra : List Cond) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.S7_1_4.rule5.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update env "x" u) Rubi.S7_1_4.rule5.body) :
    ¬ ({Rubi.S7_1_4.rule5 with conditions:=Rubi.S7_1_4.rule5.conditions++extra} : CRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.S7_1_4.rule5.integrals[0]!∈Rubi.S7_1_4.rule5.integrals by simp [Rubi.S7_1_4.rule5])
  exact asinhLogWeight_no_residual env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem asinhWeightedRoot_parameters (env:String→ℝ) (_gs:∀ g∈Rubi.S7_1_4.rule9.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined Interp.real (Function.update env "x" t) Rubi.S7_1_4.rule9.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.S7_1_4.rule9,Defined,eval,Interp.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq _ _).1 hj⟩,⟨k,(intValue?_eq _ _).1 hk⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem asinhWeightedRoot_witness :
    (∀ g∈Rubi.S7_1_4.rule9.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false) "x" u) Rubi.S7_1_4.rule9.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true false) "x" (1/2)) Rubi.S7_1_4.rule9.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S7_1_4.rule9,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.S7_1_4.rule9,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.ne',hi.le,a1,l,sq_nonneg] ; positivity
  · have av:0<1+Real.arsinh (1/2) := by linarith [Real.arsinh_nonneg_iff.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Rubi.S7_1_4.rule9,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

end

section
open OSR OSR.Calculus Filter Topology

theorem asinhWeightedRoot_real_applies : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.S7_1_4.rule9.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined Interp.real (Function.update ρ "x" u) Rubi.S7_1_4.rule9.body) ∧
    eval Interp.real (Function.update ρ "x" t) Rubi.S7_1_4.rule9.body≠0 := ⟨_,(1/2),asinhWeightedRoot_witness⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_three
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi712r5Nondeg_admissible : next2Samples_Admissible Rubi.S7_1_2.rule5_nondegenerate (param (2) (-3)) (2) := by
  constructor
  · intro h hh
    simp only [Rubi.S7_1_2.rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, param]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have hA := Real.arsinh_nonneg_iff.mpr (show 0 ≤ w by linarith)
    atSample [Rubi.S7_1_2.rule5_nondegenerate, Defined, eval, Interp.real, param]
    positivity

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi714r17Nondeg_admissible : Rubi.S7_1_4.Admits Rubi.S7_1_4.rule20_nondegenerate (Rubi.S7_1_4.sample (2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.S7_1_4.rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.S7_1_4.rule20_nondegenerate, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_four
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic

theorem rubi714r21Nondeg_feasible : finalInverseExamples_Feasible Rubi.S7_1_4.rule24_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S7_1_4.rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S7_1_4.rule24_nondegenerate, Defined, eval, Interp.real, inverseSample]

end

end OSR.Toolkit
