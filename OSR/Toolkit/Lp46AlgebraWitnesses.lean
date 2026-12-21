module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_5.Proofs2
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Rubi.C1.S1_1_2_7.Proofs1
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_8.Proofs4
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.C1.S1_2_2_3.Proofs3
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Syntax.Lp46AlgebraWitnesses

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def lp46AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1134c70_sample [CharZero K] (I : Interp K) : lp46AlgebraWitnesses_Active I Rubi.S1_1_3_4.rule70 := by
  let sample := fun s:String => if s="b" ∨ s="m" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_3_4.rule70,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_3_4.rule70,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4] at *
  · projectNum [Rubi.S1_1_3_4.rule70,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4]

theorem r1134c70_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_3_4.rule70 := r1134c70_sample _

theorem r1134c70_complex_active : lp46AlgebraWitnesses_Active Interp.complex Rubi.S1_1_3_4.rule70 := r1134c70_sample _

theorem r1127c1_sample [CharZero K] (I : Interp K) : lp46AlgebraWitnesses_Active I Rubi.S1_1_2_7.rule1 := by
  let sample := fun s:String => if s="b" ∨ s="d" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4] at *
  · projectNum [Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4]

theorem r1127c1_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_7.rule1 := r1127c1_sample _

theorem r1127c1_complex_active : lp46AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_7.rule1 := r1127c1_sample _

theorem r1127c1Nondeg_sample [CharZero K] (I : Interp K) : lp46AlgebraWitnesses_Active I Rubi.S1_1_2_7.rule1_nondegenerate := by
  let sample := fun s:String => if s="b" ∨ s="d" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_7.rule1_nondegenerate,Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_2_7.rule1_nondegenerate,Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4] at *
  · projectNum [Rubi.S1_1_2_7.rule1_nondegenerate,Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4]

theorem r1127c1Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_7.rule1_nondegenerate := r1127c1Nondeg_sample _

theorem r1127c1Nondeg_complex_active : lp46AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_7.rule1_nondegenerate := r1127c1Nondeg_sample _

theorem r1128c94_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule94 := by
  let sample := fun s:String => if s="n" then -1 else if s="d" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1128c94_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule94 := r1128c94_sample

theorem r1128c94Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule94_nondegenerate := by
  let sample := fun s:String => if s="n" then -1 else if s="d" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule94_nondegenerate,Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule94_nondegenerate,Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_8.rule94_nondegenerate,Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1128c94Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule94_nondegenerate := r1128c94Nondeg_sample

theorem r1125c31_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule31 := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1125c31_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule31 := r1125c31_sample

theorem r1125c31Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule31_nondegenerate := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_5.rule31_nondegenerate,Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_5.rule31_nondegenerate,Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_5.rule31_nondegenerate,Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1125c31Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule31_nondegenerate := r1125c31Nondeg_sample

theorem r1125c32_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule32 := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1125c32_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule32 := r1125c32_sample

theorem r1125c32Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule32_nondegenerate := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_5.rule32_nondegenerate,Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_5.rule32_nondegenerate,Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_5.rule32_nondegenerate,Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1125c32Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule32_nondegenerate := r1125c32Nondeg_sample

theorem r1223c62_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule62 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1223c62_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule62 := r1223c62_sample

theorem r1223c62Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule62_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_3.rule62_nondegenerate,Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_3.rule62_nondegenerate,Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_2_2_3.rule62_nondegenerate,Rubi.S1_2_2_3.rule62,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1223c62Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule62_nondegenerate := r1223c62Nondeg_sample

theorem r1223c63_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule63 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_3.rule63,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_3.rule63,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_2_2_3.rule63,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1223c63_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_3.rule63 := r1223c63_sample

theorem r1126c19_sample [CharZero K] (I : Interp K) : lp46AlgebraWitnesses_Active I Rubi.S1_1_2_6.rule19 := by
  let sample := fun s:String => if s="m" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4] at *
  · projectNum [Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp46AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp46AlgebraWitnesses_cast4]

theorem r1126c19_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule19 := r1126c19_sample _

theorem r1126c19_complex_active : lp46AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_6.rule19 := r1126c19_sample _

theorem r1126c19Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule19_nondegenerate := by
  let sample := fun s:String => if s="m" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_6.rule19_nondegenerate,Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_6.rule19_nondegenerate,Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_1_2_6.rule19_nondegenerate,Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_5.realNeg,Rubi.S1_1_2_5.realZero,Rubi.S1_1_2_5.realOne,Rubi.S1_1_2_5.realTwo,Rubi.S1_1_2_5.realThree,Rubi.S1_1_2_5.realFour,Real.sqrt_eq_zero']

theorem r1126c19Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule19_nondegenerate := r1126c19Nondeg_sample

end

end OSR.Toolkit
