module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C7.S7_1_2.Proofs
public import OSR.Rubi.C7.S7_2_2.Proofs
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Next2Samples
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.next2Samples_readTwo _root_.OSR.Toolkit.next2Samples_readOne _root_.OSR.Toolkit.readNegThree _root_.OSR.Toolkit.next2Samples_readNegOne
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def next2Samples_Admissible (r : CRule) (env : String → ℝ) (t : ℝ) : Prop :=
  (∀ h ∈ r.conditions, h.Holds Interp.real env) ∧
  ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) r.body

def param (m n : ℤ) : String → ℝ
  | "m" => m | "n" => n | _ => 1

end

section
attribute [local simp] _root_.OSR.Toolkit.next2Samples_readTwo _root_.OSR.Toolkit.next2Samples_readOne _root_.OSR.Toolkit.readNegThree _root_.OSR.Toolkit.next2Samples_readNegOne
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

end OSR.Toolkit
