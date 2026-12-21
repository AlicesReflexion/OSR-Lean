module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_1_1.Stated
public import OSR.Rubi.C1.S1_4_1.Proofs2
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Syntax.Lp47AlgebraWitnesses

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp47AlgebraWitnesses_realInt (v:ℤ) : intValue? (v:ℝ)=some v := (intValue?_eq _ _).2 rfl

theorem lp47AlgebraWitnesses_realNeg : intValue? (-1:ℝ)=some (-1) := by simpa using lp47AlgebraWitnesses_realInt (-1)

theorem lp47AlgebraWitnesses_realZero : intValue? (0:ℝ)=some 0 := by simpa using lp47AlgebraWitnesses_realInt 0

theorem lp47AlgebraWitnesses_realOne : intValue? (1:ℝ)=some 1 := by simpa using lp47AlgebraWitnesses_realInt 1

theorem lp47AlgebraWitnesses_realTwo : intValue? (2:ℝ)=some 2 := by norm_cast;exact lp47AlgebraWitnesses_realInt 2

theorem lp47AlgebraWitnesses_realFour : intValue? (4:ℝ)=some 4 := by norm_cast;exact lp47AlgebraWitnesses_realInt 4

theorem lp47AlgebraWitnesses_realThree : intValue? (3:ℝ)=some 3 := by norm_cast;exact lp47AlgebraWitnesses_realInt 3

def lp47AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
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

theorem r1111c2_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule2 := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule2,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]

theorem r1111c2_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule2 := r1111c2_sample _

theorem r1111c2_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule2 := r1111c2_sample _

theorem r1111c3_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule3 := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule3,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]

theorem r1111c3_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule3 := r1111c3_sample _

theorem r1111c3_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule3 := r1111c3_sample _

theorem r1111c4_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule4 := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule4,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]

theorem r1111c4_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule4 := r1111c4_sample _

theorem r1111c4_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule4 := r1111c4_sample _

theorem r1111c5_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule5 := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule5,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule5,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule5,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]

theorem r1111c5_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule5 := r1111c5_sample _

theorem r1111c5_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule5 := r1111c5_sample _

theorem r1111c6_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule6 := by
  let sample := fun s:String => if s="c" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule6,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule6,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4] at *
  · projectNum [Rubi.S1_1_1_1.rule6,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]

theorem r1111c6_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule6 := r1111c6_sample _

theorem r1111c6_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule6 := r1111c6_sample _

theorem r141c56_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_4_1.rule56 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]

theorem r141c56_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule56 := r141c56_sample _

theorem r141c56_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule56 := r141c56_sample _

theorem r141c56Nondeg_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_4_1.rule56_nondegenerate := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule56_nondegenerate,Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule56_nondegenerate,Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule56_nondegenerate,Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]

theorem r141c56Nondeg_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule56_nondegenerate := r141c56Nondeg_sample _

theorem r141c56Nondeg_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule56_nondegenerate := r141c56Nondeg_sample _

theorem r141c57_sample  : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule57 := by
  let sample := fun s:String => if s="a" ∨ s="n" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule57,Defined,eval,Cond.Holds,sample,Interp.real,lp47AlgebraWitnesses_realNeg,lp47AlgebraWitnesses_realZero,lp47AlgebraWitnesses_realOne,lp47AlgebraWitnesses_realTwo,lp47AlgebraWitnesses_realThree,lp47AlgebraWitnesses_realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule57,Defined,eval,Cond.Holds,sample,Interp.real,lp47AlgebraWitnesses_realNeg,lp47AlgebraWitnesses_realZero,lp47AlgebraWitnesses_realOne,lp47AlgebraWitnesses_realTwo,lp47AlgebraWitnesses_realThree,lp47AlgebraWitnesses_realFour,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule57,Defined,eval,Cond.Holds,sample,Interp.real,lp47AlgebraWitnesses_realNeg,lp47AlgebraWitnesses_realZero,lp47AlgebraWitnesses_realOne,lp47AlgebraWitnesses_realTwo,lp47AlgebraWitnesses_realThree,lp47AlgebraWitnesses_realFour,Real.sqrt_eq_zero']

theorem r141c57_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule57 := r141c57_sample

theorem r141c66_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_4_1.rule66 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule66,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule66,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4] at *
  · projectNum [Rubi.S1_4_1.rule66,Defined,eval,Cond.Holds,sample,Rubi.S1_4_1.castN1,Rubi.S1_4_1.cast0,Rubi.S1_4_1.cast1,Rubi.S1_4_1.cast2,Rubi.S1_4_1.cast3,Rubi.S1_4_1.cast4]

theorem r141c66_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule66 := r141c66_sample _

theorem r141c66_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule66 := r141c66_sample _

end

end OSR.Toolkit
