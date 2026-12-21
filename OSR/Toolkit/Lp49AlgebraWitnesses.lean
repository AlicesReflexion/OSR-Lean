module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_1_1.Proofs1
public import OSR.Rubi.C1.S1_1_1_1.Stated
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.C1.S1_4_1.Proofs1
public import OSR.Rubi.C1.S1_4_1.Proofs2
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Syntax.Lp49AlgebraWitnesses

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def lp49AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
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

theorem r1111c9_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule9 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]

theorem r1111c9_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule9 := r1111c9_sample _

theorem r1111c9_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule9 := r1111c9_sample _

theorem r1111c9Nondeg_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule9_nondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule9_nondegenerate,Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule9_nondegenerate,Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule9_nondegenerate,Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]

theorem r1111c9Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule9_nondegenerate := r1111c9Nondeg_sample _

theorem r1111c9Nondeg_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule9_nondegenerate := r1111c9Nondeg_sample _

theorem r141c34_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_4_1.rule34 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]

theorem r141c34_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule34 := r141c34_sample _

theorem r141c34_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule34 := r141c34_sample _

theorem r141c34Nondeg_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_4_1.rule34_nondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule34_nondegenerate,Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule34_nondegenerate,Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule34_nondegenerate,Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]

theorem r141c34Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule34_nondegenerate := r141c34Nondeg_sample _

theorem r141c34Nondeg_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule34_nondegenerate := r141c34Nondeg_sample _

theorem r141c2_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_4_1.rule2 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]

theorem r141c2_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule2 := r141c2_sample _

theorem r141c2_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule2 := r141c2_sample _

theorem r141c2Nondeg_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_4_1.rule2_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule2_nondegenerate,Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule2_nondegenerate,Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule2_nondegenerate,Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]

theorem r141c2Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule2_nondegenerate := r141c2Nondeg_sample _

theorem r141c2Nondeg_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule2_nondegenerate := r141c2Nondeg_sample _

theorem r141c16_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule16 := by
  let sample := fun s:String => if s="m" then -1 else if s="b" then 1 else if s="A" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']

theorem r141c16_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule16 := r141c16_sample

theorem r141c16Nondeg_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule16_nondegenerate := by
  let sample := fun s:String => if s="m" then -1 else if s="b" then 1 else if s="A" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule16_nondegenerate,Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule16_nondegenerate,Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule16_nondegenerate,Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']

theorem r141c16Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule16_nondegenerate := r141c16Nondeg_sample

theorem r141c18_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule18 := by
  let sample := fun s:String => if s="d" ∨ s="p" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="j" ∨ s="n" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule18,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule18,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule18,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']

theorem r141c18_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule18 := r141c18_sample

theorem r1221c9_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule9 := by
  let sample := fun s:String => if s="c" ∨ s="p" then -1 else if s="a" then 4 else if s="d" then 2 else if s="e" then 1 else if s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule9,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule9,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_2_1.rule9,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']

theorem r1221c9_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule9 := r1221c9_sample

theorem r1129c3_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_9.rule3 := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_9.rule3,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_9.rule3,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_1_2_9.rule3,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_4_1.realNeg,Rubi.S1_4_1.realZero,Rubi.S1_4_1.realOne,Rubi.S1_4_1.realTwo,Rubi.S1_4_1.realThree,Rubi.S1_4_1.realFour,Real.sqrt_eq_zero']

theorem r1129c3_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_9.rule3 := r1129c3_sample

theorem r1111c14_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule14 := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]

theorem r1111c14_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule14 := r1111c14_sample _

theorem r1111c14_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule14 := r1111c14_sample _

theorem r1111c14Nondeg_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule14_nondegenerate := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule14_nondegenerate,Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule14_nondegenerate,Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule14_nondegenerate,Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,Rubi.S1_1_1_1.castN1,Rubi.S1_1_1_1.cast0,Rubi.S1_1_1_1.cast1,Rubi.S1_1_1_1.cast2,Rubi.S1_1_1_1.cast3,Rubi.S1_1_1_1.cast4]

theorem r1111c14Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule14_nondegenerate := r1111c14Nondeg_sample _

theorem r1111c14Nondeg_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule14_nondegenerate := r1111c14Nondeg_sample _

end

end OSR.Toolkit
