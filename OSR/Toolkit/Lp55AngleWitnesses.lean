module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_3_6.Proofs1
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Rubi.C7.S7_3_6.Proofs1
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem atanLin_complex : ¬ Rubi.S5_3_6.rule7.Holds .complex := by
  apply Rubi.S5_3_6.falseAt .complex _ (Or.inl rfl)
  exact ⟨Or.inl (by simp [Interp.complex,Complex.I_ne_zero.symm]),Or.inr rfl⟩

def lp55AngleWitnesses_Active (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g∈r.conditions,g.Holds I env) ∧
    (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

theorem sampleActive (r : CRule)
    (hr : r=Rubi.S5_3_6.rule7_nondegenerate ∨ r=Rubi.S5_3_6.rule32 ∨ r=Rubi.S7_3_6.rule9_nondegenerate ∨ r=Rubi.S7_3_6.rule36) : lp55AngleWitnesses_Active .real r := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using (intValue?_eq (2:ℝ) 2).2 (by norm_num)
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq ..).2 (by norm_num)
  have neg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)
  refine ⟨Rubi.S5_3_6.setting 1,?_,?_,?_⟩
  · rcases hr with h|h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule7_nondegenerate,Rubi.S5_3_6.rule7,Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,Cond.Holds,eval,Interp.real,two,one]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    rcases hr with h|h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule7_nondegenerate,Rubi.S5_3_6.rule7,Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,eval,Interp.real,neg,two,one,hv]
  · rcases hr with h|h|h|h <;> subst r <;> projectNum [Rubi.S5_3_6.rule7_nondegenerate,Rubi.S5_3_6.rule7,Rubi.S5_3_6.rule32,Rubi.S7_3_6.rule9_nondegenerate,Rubi.S7_3_6.rule9,Rubi.S7_3_6.rule36,Rubi.S5_3_6.setting,Defined,eval,Interp.real,neg,two,one]

theorem atanLinFixed_active : lp55AngleWitnesses_Active .real Rubi.S5_3_6.rule7_nondegenerate := sampleActive _ (by simp)

theorem atanSq_active : lp55AngleWitnesses_Active .real Rubi.S5_3_6.rule32 := sampleActive _ (by simp)

theorem atanhLinFixed_active : lp55AngleWitnesses_Active .real Rubi.S7_3_6.rule9_nondegenerate := sampleActive _ (by simp)

theorem atanhSq_active : lp55AngleWitnesses_Active .real Rubi.S7_3_6.rule36 := sampleActive _ (by simp)

end

end OSR.Toolkit
