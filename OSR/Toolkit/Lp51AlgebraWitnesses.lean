module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_8.Proofs3
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.C1.S1_1_2_9.Proofs2
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.C1.S1_2_1_3.Proofs2
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.C1.S1_2_2_1.Proofs1
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Syntax.Lp51AlgebraWitnesses

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp51AlgebraWitnesses_castN1 (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp51AlgebraWitnesses_cast0 (I : Interp K) : I.toInt? (0:K)=some (0:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp51AlgebraWitnesses_cast1 (I : Interp K) : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp51AlgebraWitnesses_cast2 (I : Interp K) : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp51AlgebraWitnesses_cast4 (I : Interp K) : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp51AlgebraWitnesses_cast3 (I : Interp K) : I.toInt? (3:K) = some 3 := (I.toInt?_eq _ _).2 (by norm_num)

def lp51AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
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

theorem r1221c10_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule10 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1221c10Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule10_nondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule10_nondegenerate,Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule10_nondegenerate,Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · projectNum [Rubi.S1_2_2_1.rule10_nondegenerate,Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1221c10_without_e : ¬ Rubi.S1_2_2_1.rule10.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · refine ⟨Rubi.S1_2_2_1.rule10.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_2_2_1.rule10,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1221c11_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule11 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1221c11Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_1.rule11_nondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_2_1.rule11_nondegenerate,Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule11_nondegenerate,Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · projectNum [Rubi.S1_2_2_1.rule11_nondegenerate,Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1221c11_without_e : ¬ Rubi.S1_2_2_1.rule11.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · refine ⟨Rubi.S1_2_2_1.rule11.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_2_2_1.rule11,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1128c72_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule72 := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · projectNum [Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1128c72Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule72_nondegenerate := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule72_nondegenerate,Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule72_nondegenerate,Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · projectNum [Rubi.S1_1_2_8.rule72_nondegenerate,Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1128c52_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule52 := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]; positivity
  · projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1128c52Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule52_nondegenerate := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule52_nondegenerate,Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule52_nondegenerate,Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]; positivity
  · projectNum [Rubi.S1_1_2_8.rule52_nondegenerate,Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1128c52_without_d : ¬ Rubi.S1_1_2_8.rule52.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="b" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · refine ⟨Rubi.S1_1_2_8.rule52.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1129c29_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_9.rule29 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]; positivity
  · projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1129c29Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_9.rule29_nondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_9.rule29_nondegenerate,Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_9.rule29_nondegenerate,Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]; positivity
  · projectNum [Rubi.S1_1_2_9.rule29_nondegenerate,Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1129c29_without_e : ¬ Rubi.S1_1_2_9.rule29.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · refine ⟨Rubi.S1_1_2_9.rule29.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1213c35_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule35 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]; positivity
  · projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1213c35Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_2_1_3.rule35_nondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_2_1_3.rule35_nondegenerate,Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule35_nondegenerate,Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]; positivity
  · projectNum [Rubi.S1_2_1_3.rule35_nondegenerate,Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

theorem r1213c35_without_e : ¬ Rubi.S1_2_1_3.rule35.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]
  · refine ⟨Rubi.S1_2_1_3.rule35.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_2_1_3.rule35,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_8.realNeg,Rubi.S1_1_2_8.realZero,Rubi.S1_1_2_8.realOne,Rubi.S1_1_2_8.realTwo,Rubi.S1_1_2_8.realThree,Rubi.S1_1_2_8.realFour]

end

end OSR.Toolkit
