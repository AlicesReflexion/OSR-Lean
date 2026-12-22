module

public import OSR.Rubi.C4.S4_7_9.Proofs2
public import OSR.Toolkit.Witnesses.General

@[expose] public section
noncomputable section

/-! Checks of rules (miscellaneous trigonometric): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem r479c100_real_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.real Rubi.S4_7_9.rule100 env t := by
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "v" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one
open OSR OSR.Calculus Filter Topology

theorem r479c100_complex_applies : ∃ env t, lp50ElementaryApplicability_AdmitsNonzero Interp.complex Rubi.S4_7_9.rule100 env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "v" then 0 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.S4_7_9.rule100,Rubi.S4_7_9.rule100,env,Cond.Holds,Defined,eval,Interp.complex,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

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

theorem rubi479r49Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_7_9.rule49_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p479r49real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_7_9.rule49_nondegenerate,Rubi.S4_7_9.rule49_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_7_9.rule49_nondegenerate, Rubi.S4_7_9.rule49_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p479r49real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [Rubi.S4_7_9.rule49_nondegenerate, Rubi.S4_7_9.rule49_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p479r49real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p479r50real : String → ℝ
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

theorem rubi479r50Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_7_9.rule50_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p479r50real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_7_9.rule50_nondegenerate,Rubi.S4_7_9.rule50_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_7_9.rule50_nondegenerate, Rubi.S4_7_9.rule50_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p479r50real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [Rubi.S4_7_9.rule50_nondegenerate, Rubi.S4_7_9.rule50_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p479r50real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

end

end OSR.Toolkit
