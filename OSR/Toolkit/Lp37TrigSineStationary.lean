module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rule
public import OSR.Toolkit.IntegrationRecovered
public import OSR.Toolkit.LocalSimp.Lp37TrigSineStationary
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SourceWitness

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37TrigSineStationary_readTwo _root_.OSR.Toolkit.lp37TrigSineStationary_readNegOne
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary : Cond := .eq (.var "f") (.int 0)

def _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular : Cond := .ne (.app1 .cos (.var "e")) (.int 0)

/-- Deleting the stationary phase permits the source to meet a cosine zero. -/
def _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving : CRule :=
  { rubi_4_1_2_3_r21 with
    conditions := rubi_4_1_2_3_r21.conditions ++ [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular] }

def lp37TrigSineStationary_variablePhase (s : String) : ℝ :=
  if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "f" then 1 else if s = "d" then -1 else 0

theorem rubi4123r21_drop_stationary : ¬ (_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving.Holds .real) := by
  apply badRec _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving rfl lp37TrigSineStationary_variablePhase (Real.pi / 2)
  · intro j hj
    simp only [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving,rubi_4_1_2_3_r21,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving,rubi_4_1_2_3_r21,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.regular,lp37TrigSineStationary_variablePhase,Cond.Holds,Defined,eval,Interp.real]
  · have near : ∀ᶠ w in 𝓝 (Real.pi/2), 0 < Real.sin w :=
      Real.continuous_sin.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < Real.sin (Real.pi/2)))
    filter_upwards [near] with w hw
    have hi := Real.sin_le_one w
    have lo := Real.neg_one_le_sin w
    norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving,rubi_4_1_2_3_r21,lp37TrigSineStationary_variablePhase,Defined,eval,Interp.real,Fn.csc,hw.ne']
    constructor <;> linarith
  · intro Φ
    norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.moving,rubi_4_1_2_3_r21,lp37TrigSineStationary_variablePhase,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,recEnv]

def _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly : CRule :=
  { rubi_4_1_2_3_r21 with
    conditions := rubi_4_1_2_3_r21.conditions ++ [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary] }

noncomputable def lp37TrigSineStationary_constantPole (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "b" ∨ s = "c" then 1 else if s = "d" then -1 else 0

theorem rubi4123r21_drop_regular : ¬ (_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly.Holds .real) := by
  apply badRec _root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly rfl lp37TrigSineStationary_constantPole 0
  · intro j hj
    simp only [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly,rubi_4_1_2_3_r21,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    rfl
  · intro g hg
    simp only [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly,rubi_4_1_2_3_r21,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.stationary,lp37TrigSineStationary_constantPole,Cond.Holds,Defined,eval,Interp.real]
  · exact Eventually.of_forall fun w => by
      norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly,rubi_4_1_2_3_r21,lp37TrigSineStationary_constantPole,Defined,eval,Interp.real,Fn.csc]
  · intro Φ
    norm_num [_root_.OSR.Handoff.Lp37TrigSineStationary.Helpers.fixedOnly,rubi_4_1_2_3_r21,lp37TrigSineStationary_constantPole,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,recEnv]

end

end OSR.Toolkit
