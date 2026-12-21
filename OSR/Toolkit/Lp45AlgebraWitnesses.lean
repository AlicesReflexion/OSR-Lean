module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_4.Stated
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_8.Proofs2
public import OSR.Rubi.C1.S1_1_2_8.Proofs5
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.C1.S1_2_2_4.Proofs4
public import OSR.Rubi.C1.S1_2_2_4.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def lp45AlgebraWitnesses_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

theorem r1126c13_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_6.rule13 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4] at *

  · norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]

theorem r1126c13_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule13 := r1126c13_sample _

theorem r1126c13_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_6.rule13 := r1126c13_sample _

theorem r1126c13Nondeg_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_6.rule13_nondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_6.rule13_nondegenerate,Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_6.rule13_nondegenerate,Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4] at *

  · norm_num [Rubi.S1_1_2_6.rule13_nondegenerate,Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]

theorem r1126c13Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule13_nondegenerate := r1126c13Nondeg_sample _

theorem r1126c13Nondeg_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_6.rule13_nondegenerate := r1126c13Nondeg_sample _

theorem r1126c13_zero [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" (Rubi.S1_1_2_6.rule13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule13.body Rubi.S1_1_2_6.rule13.result Rubi.S1_1_2_6.rule13.integrals := by
  let sample := fun s:String => if s="e" ∨ s="f" then 0 else (1:K)
  let first := eval I (Function.update sample "x" (1:K)) (Rubi.S1_1_2_6.rule13.integrals[0]).2
  let second := eval I (Function.update sample "x" (1:K)) (Rubi.S1_1_2_6.rule13.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4] at *

  · intro j mem
    simp [Rubi.S1_1_2_6.rule13] at mem
    rcases mem with rfl|rfl
    · simpa [first,Rubi.S1_1_2_6.rule13] using (hasDerivAt_id (1:K)).const_mul first
    · simpa [second,Rubi.S1_1_2_6.rule13] using (hasDerivAt_id (1:K)).const_mul second
  · norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4,recEnv]

theorem r1126c13_real_zero : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_6.rule13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule13.body Rubi.S1_1_2_6.rule13.result Rubi.S1_1_2_6.rule13.integrals := r1126c13_zero _

theorem r1126c13_complex_zero : ¬ AntiderivRecHolds Interp.complex "x" (Rubi.S1_1_2_6.rule13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule13.body Rubi.S1_1_2_6.rule13.result Rubi.S1_1_2_6.rule13.integrals := r1126c13_zero _

theorem r1126c14_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule14 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1126c14_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule14 := r1126c14_sample

theorem r1126c14Nondeg_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule14_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_6.rule14_nondegenerate,Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_6.rule14_nondegenerate,Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.S1_1_2_6.rule14_nondegenerate,Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1126c14Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule14_nondegenerate := r1126c14Nondeg_sample

theorem r1126c14_zero  : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_6.rule14.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule14.body Rubi.S1_1_2_6.rule14.result Rubi.S1_1_2_6.rule14.integrals := by
  let sample := fun s:String => if s="e" ∨ s="f" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (Rubi.S1_1_2_6.rule14.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (Rubi.S1_1_2_6.rule14.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *

  · intro j mem
    simp [Rubi.S1_1_2_6.rule14] at mem
    rcases mem with rfl|rfl
    · simpa [first,Rubi.S1_1_2_6.rule14] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,Rubi.S1_1_2_6.rule14] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero',recEnv]

theorem r1126c14_real_zero : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_6.rule14.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule14.body Rubi.S1_1_2_6.rule14.result Rubi.S1_1_2_6.rule14.integrals := r1126c14_zero

theorem r1128c43_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_8.rule43 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4] at *

  · norm_num [Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]

theorem r1128c43_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule43 := r1128c43_sample _

theorem r1128c43_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_8.rule43 := r1128c43_sample _

theorem r1128c43Nondeg_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_8.rule43_nondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule43_nondegenerate,Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_8.rule43_nondegenerate,Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4] at *

  · norm_num [Rubi.S1_1_2_8.rule43_nondegenerate,Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]

theorem r1128c43Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule43_nondegenerate := r1128c43Nondeg_sample _

theorem r1128c43Nondeg_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_8.rule43_nondegenerate := r1128c43Nondeg_sample _

theorem r1127c55_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_7.rule55 := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_7.rule55,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [Rubi.S1_1_2_7.rule55,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4] at *
    all_goals tauto
  · norm_num [Rubi.S1_1_2_7.rule55,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]

theorem r1127c55_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_7.rule55 := r1127c55_sample _

theorem r1127c55_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_7.rule55 := r1127c55_sample _

theorem r1128c109_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_8.rule109 := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule109,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [Rubi.S1_1_2_8.rule109,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4] at *
    all_goals tauto
  · norm_num [Rubi.S1_1_2_8.rule109,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]

theorem r1128c109_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule109 := r1128c109_sample _

theorem r1128c109_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_8.rule109 := r1128c109_sample _

theorem r1124c62_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_4.rule62 := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule62,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z^2) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z^2) 1 ≠ 0)
    have h1 : ContinuousAt (fun z:K => 2+z^2) 1 := by fun_prop
    have v1 := h1.eventually_ne (by norm_num : (fun z:K => 2+z^2) 1 ≠ 0)
    filter_upwards [v0,v1] with z v0 v1
    norm_num [Rubi.S1_1_2_4.rule62,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4] at *
    all_goals tauto
  · norm_num [Rubi.S1_1_2_4.rule62,Defined,eval,Cond.Holds,sample,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast0,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast3,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast4]

theorem r1124c62_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_4.rule62 := r1124c62_sample _

theorem r1124c62_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_4.rule62 := r1124c62_sample _

theorem r1124c49_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_4.rule49 := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule49,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_4.rule49,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_1_2_4.rule49,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1124c49_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_4.rule49 := r1124c49_sample

theorem r1224c95_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_4.rule95 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1224c95_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_4.rule95 := r1224c95_sample

theorem r1224c95Nondeg_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_4.rule95_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_2_2_4.rule95_nondegenerate,Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_2_2_4.rule95_nondegenerate,Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_2_2_4.rule95_nondegenerate,Rubi.S1_2_2_4.rule95,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1224c95Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_2_2_4.rule95_nondegenerate := r1224c95Nondeg_sample

theorem r1128c112_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule112 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1128c112_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule112 := r1128c112_sample

theorem r1128c112Nondeg_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule112_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule112_nondegenerate,Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule112_nondegenerate,Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.S1_1_2_8.rule112_nondegenerate,Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1128c112Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule112_nondegenerate := r1128c112Nondeg_sample

theorem r1128c106_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule106 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1128c106_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule106 := r1128c106_sample

theorem r1128c106Nondeg_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule106_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule106_nondegenerate,Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule106_nondegenerate,Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_1_2_8.rule106_nondegenerate,Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']

theorem r1128c106Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule106_nondegenerate := r1128c106Nondeg_sample

theorem r1128c106_dropd  : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_8.rule106.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.S1_1_2_8.rule106.body Rubi.S1_1_2_8.rule106.result Rubi.S1_1_2_8.rule106.integrals := by
  let sample := fun s:String => if s="d" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (Rubi.S1_1_2_8.rule106.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (Rubi.S1_1_2_8.rule106.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · intro j mem
    simp [Rubi.S1_1_2_8.rule106] at mem
    rcases mem with rfl|rfl
    · simpa [first,Rubi.S1_1_2_8.rule106] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,Rubi.S1_1_2_8.rule106] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,Rubi.S1_1_2_6.realNeg,Rubi.S1_1_2_6.realZero,Rubi.S1_1_2_6.realOne,Rubi.S1_1_2_6.realTwo,Rubi.S1_1_2_6.realThree,Rubi.S1_1_2_6.realFour,Real.sqrt_eq_zero',recEnv]

theorem r1128c106_real_dropd : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_8.rule106.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.S1_1_2_8.rule106.body Rubi.S1_1_2_8.rule106.result Rubi.S1_1_2_8.rule106.integrals := r1128c106_dropd

theorem r1126c13_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_6.rule13.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,zero] at ok

theorem r1126c14_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_6.rule14.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,zero] at ok

theorem r1128c43_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_8.rule43.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_8.rule43,Defined,eval,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,zero] at ok

theorem r1224c95_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_2_4.rule95.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_2_4.rule95,Defined,eval,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,zero] at ok

theorem r1128c112_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_8.rule112.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_8.rule112,Defined,eval,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,zero] at ok

theorem r1128c106_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_8.rule106.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Rubi.S1_1_2_6.lp45AlgebraWitnesses_castN1,Rubi.S1_1_2_6.lp45AlgebraWitnesses_cast2,zero] at ok

theorem r1126c13_real_keep_denominator : ¬ AntiderivRecHolds Interp.real "x"
    (Rubi.S1_1_2_6.rule13.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.S1_1_2_6.rule13.body Rubi.S1_1_2_6.rule13.result Rubi.S1_1_2_6.rule13.integrals :=
  Rubi.S1_1_2_6.r1126c13_refute _

theorem r1126c13_complex_keep_denominator : ¬ AntiderivRecHolds Interp.complex "x"
    (Rubi.S1_1_2_6.rule13.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.S1_1_2_6.rule13.body Rubi.S1_1_2_6.rule13.result Rubi.S1_1_2_6.rule13.integrals :=
  Rubi.S1_1_2_6.r1126c13_refute _

theorem r1126c14_real_keep_denominator : ¬ AntiderivRecHolds Interp.real "x"
    (Rubi.S1_1_2_6.rule14.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.S1_1_2_6.rule14.body Rubi.S1_1_2_6.rule14.result Rubi.S1_1_2_6.rule14.integrals :=
  Rubi.S1_1_2_6.r1126c14_refute

theorem r1128c106_real_keep_denominator : ¬ AntiderivRecHolds Interp.real "x"
    (Rubi.S1_1_2_8.rule106.conditions ++ [.ne (.var "d") (.int 0)]) Rubi.S1_1_2_8.rule106.body Rubi.S1_1_2_8.rule106.result Rubi.S1_1_2_8.rule106.integrals :=
  Rubi.S1_1_2_8.r1128c106_refute

end

end OSR.Toolkit
