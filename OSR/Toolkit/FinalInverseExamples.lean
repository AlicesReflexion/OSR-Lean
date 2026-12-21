module

public import OSR.Calculus
public import OSR.Handoff.FinalInverseSupport
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C5.S5_1_1.Proofs
public import OSR.Rubi.C5.S5_1_2.Proofs
public import OSR.Rubi.C5.S5_1_3.Proofs1
public import OSR.Rubi.C5.S5_1_4.Proofs1
public import OSR.Rubi.C5.S5_1_4.Proofs2
public import OSR.Rubi.C5.S5_3_2.Proofs
public import OSR.Rubi.C5.S5_3_4.Proofs1
public import OSR.Rubi.C7.S7_1_4.Proofs1
public import OSR.Rubi.C7.S7_2_3.Proofs
public import OSR.Rubi.C7.S7_2_4.Proofs2
public import OSR.Rubi.C7.S7_2_6.Proofs1
public import OSR.Rule
public import OSR.Toolkit.InverseTrigonometric
public import OSR.Toolkit.LocalSimp.FinalInverseExamples
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.finalInverseExamples_readTwo _root_.OSR.Toolkit.finalInverseExamples_readPlus _root_.OSR.Toolkit.finalInverseExamples_readOne _root_.OSR.Toolkit.finalInverseExamples_readMinusOne _root_.OSR.Toolkit.finalInverseExamples_readMinus _root_.OSR.Toolkit.readFour _root_.OSR.Toolkit.finalInverseExamples_readCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

def inverseSample (sgn : ℤ) (key : String) : ℝ :=
  if key="e" then sgn else if key="e2" then -1 else 1

def finalInverseExamples_Feasible (r : CRule) (ρ : String → ℝ) (t : ℝ) : Prop :=
  (∀ c ∈ r.conditions, c.Holds Interp.real ρ) ∧
    ∀ᶠ v in 𝓝 t, Defined Interp.real (Function.update ρ "x" v) r.body

end

section
attribute [local simp] _root_.OSR.Toolkit.finalInverseExamples_readTwo _root_.OSR.Toolkit.finalInverseExamples_readPlus _root_.OSR.Toolkit.finalInverseExamples_readOne _root_.OSR.Toolkit.finalInverseExamples_readMinusOne _root_.OSR.Toolkit.finalInverseExamples_readMinus _root_.OSR.Toolkit.readFour _root_.OSR.Toolkit.finalInverseExamples_readCast
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi511r5Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_1.rule5_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_1.rule5_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_1.rule5_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi511r6Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_1.rule6_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_1.rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_1.rule6_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi512r11Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_2.rule13_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_2.rule13_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_2.rule13_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi512r12Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_2.rule14_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_2.rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_2.rule14_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi513r13Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_3.rule17_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_3.rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_3.rule17_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi513r14Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_3.rule18_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_3.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_3.rule18_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r1Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_4.rule1_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_4.rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_4.rule1_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r2Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_4.rule2_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_4.rule2_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_4.rule2_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r36Nondeg_feasible : finalInverseExamples_Feasible rubi514r36Nondeg (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi514r36Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    have sq : 0 < 1 + -w^2 := by nlinarith only [mul_pos (sub_pos.mpr h₂) (show 0 < 1+w by linarith)]
    have rn := (Real.sqrt_pos.2 sq).ne'
    norm_num [rubi514r36Nondeg, Defined, eval, Interp.real, inverseSample, abs_of_pos h₁, rn]
    all_goals domainCheck

theorem rubi514r41Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_4.rule47_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_4.rule47_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_4.rule47_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi514r42Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_1_4.rule48_nondegenerate (inverseSample (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_1_4.rule48_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_1_4.rule48_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi516r29Nondeg_feasible : finalInverseExamples_Feasible rubi516r29Nondeg (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [rubi516r29Nondeg, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [rubi516r29Nondeg, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi532r5Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_3_2.rule5_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_3_2.rule5_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_3_2.rule5_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi532r6Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_3_2.rule6_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_3_2.rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_3_2.rule6_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi534r19Nondeg_feasible : finalInverseExamples_Feasible Rubi.S5_3_4.rule25_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S5_3_4.rule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S5_3_4.rule25_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi714r21Nondeg_feasible : finalInverseExamples_Feasible Rubi.S7_1_4.rule24_nondegenerate (inverseSample (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.S7_1_4.rule24_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S7_1_4.rule24_nondegenerate, Defined, eval, Interp.real, inverseSample]

theorem rubi723r18Nondeg_feasible : finalInverseExamples_Feasible Rubi.S7_2_3.rule20_nondegenerate (inverseSample (1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.S7_2_3.rule20_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S7_2_3.rule20_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi724r38Nondeg_feasible : finalInverseExamples_Feasible Rubi.S7_2_4.rule45_nondegenerate (inverseSample (-1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.S7_2_4.rule45_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S7_2_4.rule45_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

theorem rubi726r17Nondeg_feasible : finalInverseExamples_Feasible Rubi.S7_2_6.rule17_nondegenerate (inverseSample (1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.S7_2_6.rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, inverseSample]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.S7_2_6.rule17_nondegenerate, Defined, eval, Interp.real, inverseSample]
    all_goals domainCheck

end

end OSR.Toolkit
