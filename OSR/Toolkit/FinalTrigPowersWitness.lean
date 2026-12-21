module

public import OSR.Calculus
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C3.S3_2_2.Proofs
public import OSR.Rubi.C3.S3_2_3.Proofs
public import OSR.Rubi.C4.S4_1_0_3.Proofs
public import OSR.Rubi.C4.S4_3_1_2.Proofs1
public import OSR.Rubi.C4.S4_5_1_3.Proofs
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.FinalTrigPowersWitness
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.rdZero _root_.OSR.Toolkit.finalTrigPowersWitness_rdTwo _root_.OSR.Toolkit.rdOne _root_.OSR.Toolkit.finalTrigPowersWitness_rdNeg _root_.OSR.Toolkit.finalTrigPowersWitness_rd
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def finalTrigPowersWitness_Feasible (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) r.body

theorem rubi4103r2Nondeg_feasible : ∃ ρ t, finalTrigPowersWitness_Feasible Rubi.S4_1_0_3.rule2_nondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [Rubi.S4_1_0_3.rule2_nondegenerate,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,Cond.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [Rubi.S4_1_0_3.rule2_nondegenerate,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,sw,cw]

theorem rubi4312r21Nondeg_feasible : ∃ ρ t, finalTrigPowersWitness_Feasible Rubi.S4_3_1_2.rule23_nondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else if key="m" then 2 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [Rubi.S4_3_1_2.rule23_nondegenerate,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,Cond.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [Rubi.S4_3_1_2.rule23_nondegenerate,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,sw,cw]

theorem rubi4513r3Nondeg_feasible : ∃ ρ t, finalTrigPowersWitness_Feasible Rubi.S4_5_1_3.rule4_nondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="e" then Real.pi/4 else if key="a" then 2 else 1
  refine ⟨env,0,?_,?_⟩
  · rn [Rubi.S4_5_1_3.rule4_nondegenerate,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,Cond.Holds]
  · have S : Real.sin (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.sin_pi_div_four]; positivity
    have C : Real.cos (Real.pi/4+(0:ℝ))≠0 := by rw [add_zero,Real.cos_pi_div_four]; positivity
    have nearS : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.sin (Real.pi/4+w)) 0 by fun_prop).eventually_ne S
    have nearC : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos (Real.pi/4+w)≠0 :=
      (show ContinuousAt (fun w => Real.cos (Real.pi/4+w)) 0 by fun_prop).eventually_ne C
    filter_upwards [nearS,nearC] with w sw cw
    rn [Rubi.S4_5_1_3.rule4_nondegenerate,Defined,eval,Interp.real,env,Fn.sec,Fn.csc,sw,cw]

theorem rubi323r11Nondeg_feasible : ∃ ρ t, finalTrigPowersWitness_Feasible Rubi.S3_2_3.rule15_nondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="A" ∨ key="f" then 2 else if key="B" then 3 else 1
  refine ⟨env,1,?_,?_⟩
  · rn [Rubi.S3_2_3.rule15_nondegenerate,Defined,eval,Interp.real,env,Cond.Holds,Cond.Holds]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rn [Rubi.S3_2_3.rule15_nondegenerate,Defined,eval,Interp.real,env,Cond.Holds]
    all_goals (repeat' apply And.intro) <;> positivity

theorem rubi322r7Nondeg_feasible : ∃ ρ t, finalTrigPowersWitness_Feasible Rubi.S3_2_2.rule8_nondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="b" then 2 else if key="mn" then -1 else 1
  refine ⟨env,1,?_,?_⟩
  · rn [Rubi.S3_2_2.rule8_nondegenerate,Defined,eval,Interp.real,env,Cond.Holds,Cond.Holds]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rn [Rubi.S3_2_2.rule8_nondegenerate,Defined,eval,Interp.real,env,Cond.Holds]
    all_goals (repeat' apply And.intro) <;> positivity

theorem rubi322r8Nondeg_feasible : ∃ ρ t, finalTrigPowersWitness_Feasible Rubi.S3_2_2.rule9_nondegenerate ρ t := by
  let env : String → ℝ := fun key => if key="b" then 2 else if key="mn" then -1 else 1
  refine ⟨env,1,?_,?_⟩
  · rn [Rubi.S3_2_2.rule9_nondegenerate,Defined,eval,Interp.real,env,Cond.Holds,Cond.Holds]
  · filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    rn [Rubi.S3_2_2.rule9_nondegenerate,Defined,eval,Interp.real,env,Cond.Holds]
    all_goals (repeat' apply And.intro) <;> positivity

end

end OSR.Toolkit
