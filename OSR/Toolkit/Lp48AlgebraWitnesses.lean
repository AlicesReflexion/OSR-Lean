module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_2_1_1.Proofs1
public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Rubi.C1.S1_2_2_1.Proofs1
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.C1.S1_4_1.Proofs2
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Syntax.Lp48AlgebraWitnesses

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp48AlgebraWitnesses_realInt (v:ℤ) : intValue? (v:ℝ)=some v := (intValue?_eq _ _).2 rfl

theorem lp48AlgebraWitnesses_realNeg : intValue? (-1:ℝ)=some (-1) := by simpa using lp48AlgebraWitnesses_realInt (-1)

theorem lp48AlgebraWitnesses_realZero : intValue? (0:ℝ)=some 0 := by simpa using lp48AlgebraWitnesses_realInt 0

theorem lp48AlgebraWitnesses_realOne : intValue? (1:ℝ)=some 1 := by simpa using lp48AlgebraWitnesses_realInt 1

theorem lp48AlgebraWitnesses_realTwo : intValue? (2:ℝ)=some 2 := by norm_cast;exact lp48AlgebraWitnesses_realInt 2

theorem lp48AlgebraWitnesses_realFour : intValue? (4:ℝ)=some 4 := by norm_cast;exact lp48AlgebraWitnesses_realInt 4

theorem lp48AlgebraWitnesses_realThree : intValue? (3:ℝ)=some 3 := by norm_cast;exact lp48AlgebraWitnesses_realInt 3

def lp48AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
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

theorem r141c42_sample  : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule42 := by
  let sample := fun s:String => if s="b1" ∨ s="b2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule42,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule42,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule42,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r141c42_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule42 := r141c42_sample

theorem r141c43_sample  : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule43 := by
  let sample := fun s:String => if s="b1" ∨ s="b2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule43,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule43,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule43,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r141c43_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule43 := r141c43_sample

theorem r141c46_sample  : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule46 := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule46,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule46,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule46,Defined,eval,Cond.Holds,sample,Interp.real,lp48AlgebraWitnesses_realNeg,lp48AlgebraWitnesses_realZero,lp48AlgebraWitnesses_realOne,lp48AlgebraWitnesses_realTwo,lp48AlgebraWitnesses_realThree,lp48AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r141c46_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule46 := r141c46_sample

theorem r141c52_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule52 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r141c52_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule52 := r141c52_sample _

theorem r141c52_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule52 := r141c52_sample _

theorem r141c52Nondeg_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule52_nondegenerate := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule52_nondegenerate,Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule52_nondegenerate,Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule52_nondegenerate,Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r141c52Nondeg_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule52_nondegenerate := r141c52Nondeg_sample _

theorem r141c52Nondeg_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule52_nondegenerate := r141c52Nondeg_sample _

theorem r141c53_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule53 := by
  let sample := fun s:String => if s="c" then -2 else if s="a" then 2 else if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r141c53_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule53 := r141c53_sample _

theorem r141c53_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule53 := r141c53_sample _

theorem r141c53Nondeg_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule53_nondegenerate := by
  let sample := fun s:String => if s="c" then -2 else if s="a" then 2 else if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule53_nondegenerate,Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule53_nondegenerate,Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule53_nondegenerate,Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r141c53Nondeg_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule53_nondegenerate := r141c53Nondeg_sample _

theorem r141c53Nondeg_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule53_nondegenerate := r141c53Nondeg_sample _

theorem r141c55_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule55 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule55,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule55,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule55,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r141c55_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule55 := r141c55_sample _

theorem r141c55_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule55 := r141c55_sample _

theorem r1211c1_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_2_1_1.rule1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r1211c1_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_1.rule1 := r1211c1_sample _

theorem r1211c1_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_1.rule1 := r1211c1_sample _

theorem r1211c1Nondeg_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_2_1_1.rule1_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_1.rule1_nondegenerate,Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_1.rule1_nondegenerate,Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_2_1_1.rule1_nondegenerate,Rubi.S1_2_1_1.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r1211c1Nondeg_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_1.rule1_nondegenerate := r1211c1Nondeg_sample _

theorem r1211c1Nondeg_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_1.rule1_nondegenerate := r1211c1Nondeg_sample _

theorem r1221c3_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_2_2_1.rule3 := by
  let sample := fun s:String => if s="b" then 2 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r1221c3_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule3 := r1221c3_sample _

theorem r1221c3_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_2_2_1.rule3 := r1221c3_sample _

theorem r1221c3Nondeg_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_2_2_1.rule3_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule3_nondegenerate,Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_2_1.rule3_nondegenerate,Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4] at *
  · projectNum [Rubi.S1_2_2_1.rule3_nondegenerate,Rubi.S1_2_2_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_1.castN1,Rubi.S1_2_1_1.cast0,Rubi.S1_2_1_1.cast1,Rubi.S1_2_1_1.cast2,Rubi.S1_2_1_1.cast3,Rubi.S1_2_1_1.cast4]

theorem r1221c3Nondeg_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule3_nondegenerate := r1221c3Nondeg_sample _

theorem r1221c3Nondeg_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_2_2_1.rule3_nondegenerate := r1221c3Nondeg_sample _

end

end OSR.Toolkit
