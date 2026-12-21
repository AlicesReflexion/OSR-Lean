module

public import OSR.Calculus
public import OSR.Handoff.FinalSubst
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C3.S3_1_4.Proofs1
public import OSR.Rubi.C3.S3_1_5.Proofs1
public import OSR.Rubi.C3.S3_3.Proofs1
public import OSR.Rubi.C4.S4_1_0_2.Proofs1
public import OSR.Rubi.C4.S4_1_12.Proofs1
public import OSR.Rubi.C4.S4_1_12.Proofs2
public import OSR.Rubi.C4.S4_1_2_2.Proofs1
public import OSR.Rubi.C4.S4_1_5.Proofs1
public import OSR.Rubi.C4.S4_3_1_2.Proofs1
public import OSR.Rubi.C4.S4_3_4_2.Proofs
public import OSR.Rubi.C4.S4_7_9.Proofs2
public import OSR.Rubi.C6.S6_7_9.Proofs3
public import OSR.Rule
public import OSR.Toolkit.Logarithmic
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Sine

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def finalExamples_Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (ρ : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I ρ) ∧ ∀ᶠ w in 𝓝 t, Defined I (Function.update ρ r.x w) r.body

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

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real : String → ℝ
  | "n" => 0
  | "e" => 0
  | _ => 1

theorem rubi4102r2Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_0_2.rule2_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_0_2.rule2_nondegenerate,Rubi.S4_1_0_2.rule2_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_0_2.rule2_nondegenerate, Rubi.S4_1_0_2.rule2_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.S4_1_0_2.rule2_nondegenerate, Rubi.S4_1_0_2.rule2_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex : String → ℂ
  | "n" => 0
  | "e" => 0
  | _ => 1

theorem rubi4102r2Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_0_2.rule2_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_0_2.rule2_nondegenerate,Rubi.S4_1_0_2.rule2_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_0_2.rule2_nondegenerate, Rubi.S4_1_0_2.rule2_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.S4_1_0_2.rule2_nondegenerate, Rubi.S4_1_0_2.rule2_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4102r2complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1

theorem rubi4112r31yNondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_12.rule33_bNondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule33_bNondegenerate,Rubi.S4_1_12.rule33_bNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule33_bNondegenerate, Rubi.S4_1_12.rule33_bNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule33_bNondegenerate, Rubi.S4_1_12.rule33_bNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31yreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1

theorem rubi4112r31yNondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_12.rule33_bNondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule33_bNondegenerate,Rubi.S4_1_12.rule33_bNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule33_bNondegenerate, Rubi.S4_1_12.rule33_bNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule33_bNondegenerate, Rubi.S4_1_12.rule33_bNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r31ycomplex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1

theorem rubi4112r32Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_12.rule34_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule34_nondegenerate,Rubi.S4_1_12.rule34_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule34_nondegenerate, Rubi.S4_1_12.rule34_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule34_nondegenerate, Rubi.S4_1_12.rule34_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1

theorem rubi4112r32Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_12.rule34_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule34_nondegenerate,Rubi.S4_1_12.rule34_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule34_nondegenerate, Rubi.S4_1_12.rule34_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule34_nondegenerate, Rubi.S4_1_12.rule34_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r32complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real : String → ℝ
  | _ => 1

theorem rubi4122r1Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_2_2.rule1_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_2_2.rule1_nondegenerate,Rubi.S4_1_2_2.rule1_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,Rubi.S4_1_2_2.rule1_nondegenerate, Rubi.S4_1_2_2.rule1_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_2_2.rule1_nondegenerate, Rubi.S4_1_2_2.rule1_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex : String → ℂ
  | _ => 1

theorem rubi4122r1Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_2_2.rule1_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_2_2.rule1_nondegenerate,Rubi.S4_1_2_2.rule1_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,Rubi.S4_1_2_2.rule1_nondegenerate, Rubi.S4_1_2_2.rule1_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_2_2.rule1_nondegenerate, Rubi.S4_1_2_2.rule1_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4122r1complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real : String → ℝ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1

theorem rubi415r4Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_5.rule4_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_5.rule4_nondegenerate,Rubi.S4_1_5.rule4_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_5.rule4_nondegenerate, Rubi.S4_1_5.rule4_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.S4_1_5.rule4_nondegenerate, Rubi.S4_1_5.rule4_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p415r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex : String → ℂ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1

theorem rubi415r4Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_1_5.rule4_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_5.rule4_nondegenerate,Rubi.S4_1_5.rule4_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_5.rule4_nondegenerate, Rubi.S4_1_5.rule4_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.S4_1_5.rule4_nondegenerate, Rubi.S4_1_5.rule4_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p415r4complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3real : String → ℝ
  | "e" => 0
  | _ => 1

theorem rubi4342r3Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_3_4_2.rule3_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_3_4_2.rule3_nondegenerate,Rubi.S4_3_4_2.rule3_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_3_4_2.rule3_nondegenerate, Rubi.S4_3_4_2.rule3_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.S4_3_4_2.rule3_nondegenerate, Rubi.S4_3_4_2.rule3_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3complex : String → ℂ
  | "e" => 0
  | _ => 1

theorem rubi4342r3Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S4_3_4_2.rule3_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_3_4_2.rule3_nondegenerate,Rubi.S4_3_4_2.rule3_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_3_4_2.rule3_nondegenerate, Rubi.S4_3_4_2.rule3_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.S4_3_4_2.rule3_nondegenerate, Rubi.S4_3_4_2.rule3_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4342r3complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p33r14real : String → ℝ
  | "f" => -1
  | "c" => 2
  | _ => 1

theorem rubi33r14Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S3_3.rule14_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p33r14real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S3_3.rule14_nondegenerate,Rubi.S3_3.rule14_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S3_3.rule14_nondegenerate, Rubi.S3_3.rule14_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p33r14real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    have hq : ∀ᶠ w in 𝓝 (0:ℝ), -1+w^2 ≠ 0 :=
      (continuousAt_const.add (continuousAt_id.pow 2)).eventually_ne (by norm_num)
    have hp : ∀ᶠ w in 𝓝 (0:ℝ), 0 < 1+w := (continuousAt_const.add continuousAt_id).tendsto.eventually (lt_mem_nhds (by norm_num : 0 < (1:ℝ)+0))
    sampleDomain [Rubi.S3_3.rule14_nondegenerate, Rubi.S3_3.rule14_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p33r14real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p33r14complex : String → ℂ
  | "f" => -1
  | "c" => 2
  | _ => 1

theorem rubi33r14Nondeg_complex_admissible : finalExamples_Admits Interp.complex Rubi.S3_3.rule14_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p33r14complex 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S3_3.rule14_nondegenerate,Rubi.S3_3.rule14_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S3_3.rule14_nondegenerate, Rubi.S3_3.rule14_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p33r14complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℂ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    have hq : ∀ᶠ w in 𝓝 (0:ℂ), -1+w^2 ≠ 0 :=
      (continuousAt_const.add (continuousAt_id.pow 2)).eventually_ne (by norm_num)
    sampleDomain [Rubi.S3_3.rule14_nondegenerate, Rubi.S3_3.rule14_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p33r14complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p315r27real : String → ℝ
  | _ => 1

theorem rubi315r27Nondeg_real_admissible : finalExamples_Admits Interp.real rubi315r27Nondeg _root_.OSR.Handoff.FinalExamples.Helpers.p315r27real 1 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi315r27Nondeg,rubi315r27Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,rubi315r27Nondeg, rubi315r27Nondeg, _root_.OSR.Handoff.FinalExamples.Helpers.p315r27real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hn : ∀ᶠ w in 𝓝 (1:ℝ), w≠0 := continuousAt_id.eventually_ne one_ne_zero
    have hp := lt_mem_nhds (by norm_num : (0:ℝ)<1)
    sampleDomain [rubi315r27Nondeg, rubi315r27Nondeg, _root_.OSR.Handoff.FinalExamples.Helpers.p315r27real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p315r27complex : String → ℂ
  | _ => 1

theorem rubi315r27Nondeg_complex_admissible : finalExamples_Admits Interp.complex rubi315r27Nondeg _root_.OSR.Handoff.FinalExamples.Helpers.p315r27complex 1 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi315r27Nondeg,rubi315r27Nondeg,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    rnorm [Cond.Holds,rubi315r27Nondeg, rubi315r27Nondeg, _root_.OSR.Handoff.FinalExamples.Helpers.p315r27complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w≠0 := continuousAt_id.eventually_ne one_ne_zero
    sampleDomain [rubi315r27Nondeg, rubi315r27Nondeg, _root_.OSR.Handoff.FinalExamples.Helpers.p315r27complex, Defined, eval, Interp.complex, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p314r3real : String → ℝ
  | "m" => 0
  | _ => 1

theorem rubi314r3Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S3_1_4.rule5_listRule3_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p314r3real 1 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S3_1_4.rule5_listRule3_nondegenerate,Rubi.S3_1_4.rule5_listRule3_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S3_1_4.rule5_listRule3_nondegenerate, Rubi.S3_1_4.rule5_listRule3_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p314r3real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hn : ∀ᶠ w in 𝓝 (1:ℝ), w≠0 := continuousAt_id.eventually_ne one_ne_zero
    have hp := lt_mem_nhds (by norm_num : (0:ℝ)<1)
    sampleDomain [Rubi.S3_1_4.rule5_listRule3_nondegenerate, Rubi.S3_1_4.rule5_listRule3_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p314r3real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p315r4real : String → ℝ
  | "m" => 0
  | _ => 1

theorem rubi315r4Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S3_1_4.rule5_listRule4Section3_1_5_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p315r4real 1 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S3_1_4.rule5_listRule4Section3_1_5_nondegenerate,Rubi.S3_1_4.rule5_listRule4Section3_1_5_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S3_1_4.rule5_listRule4Section3_1_5_nondegenerate, Rubi.S3_1_4.rule5_listRule4Section3_1_5_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p315r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have hn : ∀ᶠ w in 𝓝 (1:ℝ), w≠0 := continuousAt_id.eventually_ne one_ne_zero
    have hp := lt_mem_nhds (by norm_num : (0:ℝ)<1)
    sampleDomain [Rubi.S3_1_4.rule5_listRule4Section3_1_5_nondegenerate, Rubi.S3_1_4.rule5_listRule4Section3_1_5_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p315r4real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal : String → ℝ
  | _ => 1

theorem rubi4112r11xNondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_12.rule11_xNondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule11_xNondegenerate,Rubi.S4_1_12.rule11_xNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule11_xNondegenerate, Rubi.S4_1_12.rule11_xNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule11_xNondegenerate, Rubi.S4_1_12.rule11_xNondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r11xreal, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real : String → ℝ
  | _ => 1

theorem rubi4112r12Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_12.rule12_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_1_12.rule12_nondegenerate,Rubi.S4_1_12.rule12_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_1_12.rule12_nondegenerate, Rubi.S4_1_12.rule12_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · sampleDomain [Rubi.S4_1_12.rule12_nondegenerate, Rubi.S4_1_12.rule12_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4112r12real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p479r49real : String → ℝ
  | "a" => 0
  | _ => 1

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

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p479r50real : String → ℝ
  | "a" => 0
  | _ => 1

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

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p679r51real : String → ℝ
  | "a" => 0
  | _ => 1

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

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p679r52real : String → ℝ
  | "a" => 0
  | _ => 1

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

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p4312r24real : String → ℝ
  | "e" => 0
  | _ => 1

theorem rubi4312r24Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_3_1_2.rule24_nondegenerate _root_.OSR.Handoff.FinalExamples.Helpers.p4312r24real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.S4_3_1_2.rule24_nondegenerate,Rubi.S4_3_1_2.rule24_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Cond.Holds,Rubi.S4_3_1_2.rule24_nondegenerate, Rubi.S4_3_1_2.rule24_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4312r24real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    have ha : ∀ᶠ w in 𝓝 (0:ℝ), 1+Real.tan w≠0 :=
      (show ContinuousAt (fun u:ℝ => 1+Real.tan u) 0 from continuousAt_const.add (Real.hasDerivAt_tan (by simp)).continuousAt).eventually_ne (by simp)
    sampleDomain [Rubi.S4_3_1_2.rule24_nondegenerate, Rubi.S4_3_1_2.rule24_nondegenerate, _root_.OSR.Handoff.FinalExamples.Helpers.p4312r24real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => 0
  | _ => 1

theorem rubi415r17Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_5.rule17_nondegenerate_proposal _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi415r17Nondeg,Rubi.S4_1_5.rule17_nondegenerate_proposal,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi415r17Nondeg, Rubi.S4_1_5.rule17_nondegenerate_proposal, _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [rubi415r17Nondeg, Rubi.S4_1_5.rule17_nondegenerate_proposal, _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

noncomputable def _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => Real.pi/2
  | _ => 1

theorem rubi415r18Nondeg_real_admissible : finalExamples_Admits Interp.real Rubi.S4_1_5.rule18_nondegenerate_proposal _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [rubi415r18Nondeg,Rubi.S4_1_5.rule18_nondegenerate_proposal,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Cond.Holds,rubi415r18Nondeg, Rubi.S4_1_5.rule18_nondegenerate_proposal, _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]
  · have h : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/2+w) ≠ 0 :=
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.add continuousAt_id)).eventually_ne (by simp)
    sampleDomain [rubi415r18Nondeg, Rubi.S4_1_5.rule18_nondegenerate_proposal, _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real, Defined, eval, Interp.real, in1,i0,i1,i2, Fn.sec, Fn.csc]

theorem rubi315r27Nondeg_real_unlogged_admissible :
    finalExamples_Admits Interp.real Rubi.S3_1_5.rule37_nondegenerate_proposal _root_.OSR.Handoff.FinalExamples.Helpers.p315r27real 1 :=
  rubi315r27Nondeg_real_admissible

theorem rubi315r27Nondeg_complex_unlogged_admissible :
    finalExamples_Admits Interp.complex Rubi.S3_1_5.rule37_nondegenerate_proposal _root_.OSR.Handoff.FinalExamples.Helpers.p315r27complex 1 :=
  rubi315r27Nondeg_complex_admissible

theorem rubi415r17Nondeg_real_original_admissible :
    finalExamples_Admits Interp.real rubi415r17Nondeg _root_.OSR.Handoff.FinalExamples.Helpers.p415r17real 0 := by
  refine ⟨rubi415r17Nondeg_real_admissible.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  sampleDomain [rubi415r17Nondeg,Defined,eval,Interp.real,_root_.OSR.Handoff.FinalExamples.Helpers.p415r17real,iz]

theorem rubi415r18Nondeg_real_original_admissible :
    finalExamples_Admits Interp.real rubi415r18Nondeg _root_.OSR.Handoff.FinalExamples.Helpers.p415r18real 0 := by
  refine ⟨rubi415r18Nondeg_real_admissible.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  sampleDomain [rubi415r18Nondeg,Defined,eval,Interp.real,_root_.OSR.Handoff.FinalExamples.Helpers.p415r18real,iz]

end

end OSR.Toolkit
