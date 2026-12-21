module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rule
public import OSR.Toolkit.IntegrationRecovered
public import OSR.Toolkit.LocalSimp.Lp37TrigStationary
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SourceWitness

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37TrigStationary_readTwo _root_.OSR.Toolkit.lp37TrigStationary_readNegOne
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.stationary : Cond := .eq (.var "f") (.int 0)

def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.regular : Cond := .ne (.app1 .cos (.var "e")) (.int 0)

/-- Deleting the stationary phase permits the source to meet a cotangent zero. -/
def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.moving : CRule :=
  { rubi_4_5_2_1_r29 with
    conditions := rubi_4_5_2_1_r29.conditions ++ [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.regular] }

def lp37TrigStationary_variablePhase (s : String) : ℝ :=
  if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "f" then 1 else if s = "c" then -1 else 0

theorem rubi4521r29_drop_stationary : ¬ (_root_.OSR.Handoff.Lp37TrigStationary.Helpers.moving.Holds .real) := by
  apply badRec _root_.OSR.Handoff.Lp37TrigStationary.Helpers.moving rfl lp37TrigStationary_variablePhase (Real.pi / 2)
  · intro j hj
    simp only [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.moving,rubi_4_5_2_1_r29,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.moving,rubi_4_5_2_1_r29,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.regular,lp37TrigStationary_variablePhase,Cond.Holds,Defined,eval,Interp.real]
  · have near : ∀ᶠ w in 𝓝 (Real.pi/2), 0 < Real.sin w :=
      Real.continuous_sin.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < Real.sin (Real.pi/2)))
    filter_upwards [near] with w hw
    have ge : 1 ≤ (Real.sin w)⁻¹ := (one_le_inv₀ hw).2 (Real.sin_le_one w)
    norm_num [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.moving,rubi_4_5_2_1_r29,lp37TrigStationary_variablePhase,Defined,eval,Interp.real,Fn.csc,hw.ne']
    constructor <;> linarith
  · intro Φ
    norm_num [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.moving,rubi_4_5_2_1_r29,lp37TrigStationary_variablePhase,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,recEnv]

def _root_.OSR.Handoff.Lp37TrigStationary.Helpers.fixedOnly : CRule :=
  { rubi_4_5_2_1_r29 with
    conditions := rubi_4_5_2_1_r29.conditions ++ [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.stationary] }

noncomputable def lp37TrigStationary_constantPole (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "b" ∨ s = "d" then 1 else if s = "c" then -1 else 0

theorem rubi4521r29_drop_regular : ¬ (_root_.OSR.Handoff.Lp37TrigStationary.Helpers.fixedOnly.Holds .real) := by
  apply badRec _root_.OSR.Handoff.Lp37TrigStationary.Helpers.fixedOnly rfl lp37TrigStationary_constantPole 0
  · intro j hj
    simp only [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.fixedOnly,rubi_4_5_2_1_r29,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.fixedOnly,rubi_4_5_2_1_r29,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.stationary,lp37TrigStationary_constantPole,Cond.Holds,Defined,eval,Interp.real]
  · exact Eventually.of_forall fun w => by
      norm_num [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.fixedOnly,rubi_4_5_2_1_r29,lp37TrigStationary_constantPole,Defined,eval,Interp.real,Fn.csc]
  · intro Φ
    norm_num [_root_.OSR.Handoff.Lp37TrigStationary.Helpers.fixedOnly,rubi_4_5_2_1_r29,lp37TrigStationary_constantPole,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,recEnv]

end

end OSR.Toolkit
