module

public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_0_2.Proofs1
public import OSR.Rubi.C4.S4_1_1_3.Proofs1
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Next2Samples

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam : String → ℝ
  | "m" => -1 | "n" => 0 | "e" => 0 | _ => 1

theorem cos_near : ∀ᶠ w in 𝓝 (0:ℝ), Real.cos w ≠ 0 :=
  Real.continuous_cos.continuousAt.eventually_ne (by simp)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem next2PriorSamples_iv (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl

theorem rubi4102r15Nondeg_admissible : next2Samples_Admissible Rubi.S4_1_0_2.rule17_nondegenerate _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam 0 := by
  have im : intValue? (-1:ℝ) = some (-1:ℤ) := by simpa using next2PriorSamples_iv (-1)
  have iz : intValue? (0:ℝ) = some (0:ℤ) := by simpa using next2PriorSamples_iv 0
  constructor
  · intro g hg
    simp only [Rubi.S4_1_0_2.rule17_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam]
  · filter_upwards [cos_near] with w hw
    atSample [Rubi.S4_1_0_2.rule17_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam, im, iz, hw, Fn.sec]

theorem rubi4113r1xNondeg_admissible : next2Samples_Admissible Rubi.S4_1_1_3.rule1_nondegenerate _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam 0 := by
  have im : intValue? (-1:ℝ) = some (-1:ℤ) := by simpa using next2PriorSamples_iv (-1)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := by simpa using next2PriorSamples_iv 1
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := by simpa using next2PriorSamples_iv 2
  have hs : ∀ᶠ w in 𝓝 (0:ℝ), 1 + Real.sin w ≠ 0 :=
    (continuousAt_const.add Real.continuous_sin.continuousAt).eventually_ne (by simp)
  constructor
  · intro g hg
    simp only [Rubi.S4_1_1_3.rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> atSample [Cond.Holds, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam, i2]
  · filter_upwards [cos_near, hs] with w hw hsw
    atSample [Rubi.S4_1_1_3.rule1_nondegenerate, Defined, eval, Interp.real, _root_.OSR.Handoff.Next2PriorSamples.Helpers.trigParam, im, i1, hw, hsw]

end

end OSR.Toolkit
