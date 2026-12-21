module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_3_6.Stated
public import OSR.Rubi.C1.S1_2_1_2.Proofs1
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_3.Proofs1
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.C1.S1_2_1_4.Proofs1
public import OSR.Rubi.C1.S1_2_1_4.Stated
public import OSR.Rubi.C1.S1_2_1_5.Proofs1
public import OSR.Rubi.C1.S1_2_1_5.Stated
public import OSR.Rubi.C1.S1_2_3_3.Stated
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Syntax.Lp50AlgebraWitnesses

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp50AlgebraWitnesses_realInt (v:ℤ) : intValue? (v:ℝ)=some v := (intValue?_eq _ _).2 rfl

theorem lp50AlgebraWitnesses_realNeg : intValue? (-1:ℝ)=some (-1) := by simpa using lp50AlgebraWitnesses_realInt (-1)

theorem lp50AlgebraWitnesses_realZero : intValue? (0:ℝ)=some 0 := by simpa using lp50AlgebraWitnesses_realInt 0

theorem lp50AlgebraWitnesses_realOne : intValue? (1:ℝ)=some 1 := by simpa using lp50AlgebraWitnesses_realInt 1

theorem lp50AlgebraWitnesses_realTwo : intValue? (2:ℝ)=some 2 := by norm_cast;exact lp50AlgebraWitnesses_realInt 2

theorem lp50AlgebraWitnesses_realFour : intValue? (4:ℝ)=some 4 := by norm_cast;exact lp50AlgebraWitnesses_realInt 4

theorem lp50AlgebraWitnesses_realThree : intValue? (3:ℝ)=some 3 := by norm_cast;exact lp50AlgebraWitnesses_realInt 3

def lp50AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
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

theorem r1212c1_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_2.rule1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1212c1_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_2.rule1 := r1212c1_sample _

theorem r1212c1_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_2.rule1 := r1212c1_sample _

theorem r1212c1Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_2.rule1_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_2.rule1_nondegenerate,Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_2.rule1_nondegenerate,Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_2.rule1_nondegenerate,Rubi.S1_2_1_2.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1212c1Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_2.rule1_nondegenerate := r1212c1Nondeg_sample _

theorem r1212c1Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_2.rule1_nondegenerate := r1212c1Nondeg_sample _

theorem r1213c4_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_3.rule4 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1213c4_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule4 := r1213c4_sample _

theorem r1213c4_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_3.rule4 := r1213c4_sample _

theorem r1213c4Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_3.rule4_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule4_nondegenerate,Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_3.rule4_nondegenerate,Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_3.rule4_nondegenerate,Rubi.S1_2_1_3.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1213c4Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule4_nondegenerate := r1213c4Nondeg_sample _

theorem r1213c4Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_3.rule4_nondegenerate := r1213c4Nondeg_sample _

theorem r1214c1_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_4.rule1 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1214c1_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_4.rule1 := r1214c1_sample _

theorem r1214c1_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_4.rule1 := r1214c1_sample _

theorem r1214c1Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_4.rule1_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_4.rule1_nondegenerate,Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_4.rule1_nondegenerate,Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_4.rule1_nondegenerate,Rubi.S1_2_1_4.rule1,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1214c1Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_4.rule1_nondegenerate := r1214c1Nondeg_sample _

theorem r1214c1Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_4.rule1_nondegenerate := r1214c1Nondeg_sample _

theorem r1215c3_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_5.rule3 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1215c3_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_5.rule3 := r1215c3_sample _

theorem r1215c3_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_5.rule3 := r1215c3_sample _

theorem r1215c3Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_5.rule3_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_5.rule3_nondegenerate,Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_5.rule3_nondegenerate,Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_5.rule3_nondegenerate,Rubi.S1_2_1_5.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1215c3Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_5.rule3_nondegenerate := r1215c3Nondeg_sample _

theorem r1215c3Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_5.rule3_nondegenerate := r1215c3Nondeg_sample _

theorem r1215c4_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_5.rule4 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1215c4_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_5.rule4 := r1215c4_sample _

theorem r1215c4_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_5.rule4 := r1215c4_sample _

theorem r1215c4Nondeg_sample [CharZero K] (I : Interp K) : lp50AlgebraWitnesses_Active I Rubi.S1_2_1_5.rule4_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_5.rule4_nondegenerate,Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_2_1_5.rule4_nondegenerate,Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4] at *
  · projectNum [Rubi.S1_2_1_5.rule4_nondegenerate,Rubi.S1_2_1_5.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_2_1_2.castN1,Rubi.S1_2_1_2.cast0,Rubi.S1_2_1_2.cast1,Rubi.S1_2_1_2.cast2,Rubi.S1_2_1_2.cast3,Rubi.S1_2_1_2.cast4]

theorem r1215c4Nondeg_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_5.rule4_nondegenerate := r1215c4Nondeg_sample _

theorem r1215c4Nondeg_complex_active : lp50AlgebraWitnesses_Active Interp.complex Rubi.S1_2_1_5.rule4_nondegenerate := r1215c4Nondeg_sample _

theorem r1233c64_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_3_3.rule64 := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_3_3.rule64,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_3_3.rule64,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_3_3.rule64,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r1233c64_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_3_3.rule64 := r1233c64_sample

theorem r1234c115_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_3_4.rule115 := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="m" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_3_4.rule115,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_3_4.rule115,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_3_4.rule115,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r1234c115_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_3_4.rule115 := r1234c115_sample

theorem r1136c39_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_1_3_6.rule39 := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="m" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_3_6.rule39,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_3_6.rule39,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_1_3_6.rule39,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r1136c39_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_1_3_6.rule39 := r1136c39_sample

theorem r1213c2_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule2 := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule2,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule2,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_1_3.rule2,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r1213c2_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule2 := r1213c2_sample

theorem r1213c66_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule66 := by
  let sample := fun s:String => if s="c" then -1 else if s="a" then 3 else if s="b" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule66,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule66,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_2_1_3.rule66,Defined,eval,Cond.Holds,sample,Interp.real,lp50AlgebraWitnesses_realNeg,lp50AlgebraWitnesses_realZero,lp50AlgebraWitnesses_realOne,lp50AlgebraWitnesses_realTwo,lp50AlgebraWitnesses_realThree,lp50AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r1213c66_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule66 := r1213c66_sample

end

end OSR.Toolkit
