module

public import OSR.Rubi.C1.S1_3_1List.Proofs
public import OSR.Rubi.C1.S1_4_1.Proofs1
public import OSR.Rubi.C1.S1_4_1.Proofs2
public import OSR.Rubi.C1.S1_4_3.Proofs2
public import OSR.Toolkit.Witnesses.Algebraic
public import OSR.Toolkit.Witnesses.Applies

@[expose] public section
noncomputable section

/-! Checks of rules (miscellaneous algebraic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

theorem r141c52_necessary (I : Interp K) (env : String → K) (hd : Defined I env Rubi.S1_4_1.rule52.integrals[0].2) :
    env "b" ≠ 0 := by
  intro zero
  simp [Rubi.S1_4_1.rule52,Defined,eval,toInt_neg_one,zero] at hd

theorem r141c53_necessary (I : Interp K) (env : String → K) (hd : Defined I env Rubi.S1_4_1.rule53.integrals[0].2) :
    env "b" ≠ 0 := by
  intro zero
  simp [Rubi.S1_4_1.rule53,Defined,eval,toInt_neg_one,zero] at hd

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "verifyPoint" "(" tac:tactic ")" : tactic =>
  `(tactic| ($tac <;> first | assumption | positivity | (repeat' apply And.intro <;> first | assumption | positivity)))

theorem rubi131r1Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S1_3_1List.listRule1_nondegenerate env (-1) := by
  let env : String → ℝ := fun s => if s="b" ∨ s="c" then 3 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.S1_3_1List.listRule1_nondegenerate,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · filter_upwards with v
    verifyPoint (norm_num [Rubi.S1_3_1List.listRule1_nondegenerate,Defined,eval,Interp.real,env,i2,i3,im,io])

theorem rubi133r23Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S1_4_3.rule30_nondegenerate env 2 := by
  let env : String → ℝ := fun s => if s="c" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.S1_4_3.rule30_nondegenerate,Cond.Holds,Defined,eval,Interp.real,env,i2,i3,im,io])
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with v hv
    have vpos : 0<v := by linarith
    have mq : 0< -1 + v^2 := by nlinarith [sq_nonneg (v-1)]
    have sr := Real.sqrt_pos.mpr mq
    norm_num [Rubi.S1_4_3.rule30_nondegenerate,Defined,eval,Interp.real,env,i2,i3,im,io]
    have ge : 1≤|v| := by rw [abs_of_pos vpos]; exact hv.le
    exact ⟨⟨ge,by positivity⟩,ge,vpos.ne',sr.ne'⟩

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rubi133r36Nondeg_real : Rubi.S1_4_3.rule49_nondegenerate.Holds .real := by
  change AntiderivRecHolds Interp.real "x" _ _ _ _
  intro env hc t hF
  have h2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have h3 : intValue? (3 : ℝ) = some 3 := by simpa using intValue?_intCast (α := ℝ) 3
  have hm : intValue? (-1 : ℝ) = some (-1) := by simpa using intValue?_intCast (α := ℝ) (-1)
  have hh := hc
  simp [Rubi.S1_4_3.rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, h3] at hh
  obtain ⟨hn, hd⟩ := hh
  simp [Rubi.S1_4_3.rule49_nondegenerate, Defined, eval, Interp.real, hm, h2, h3] at hF
  have hpos := cubic_radicand_pos (c := env "c") (d := env "d") (by simpa [sub_eq_add_neg] using hn)
    hF.1
  have hposN : ∀ᶠ w in 𝓝 t, 0 < env "a" + env "b" * w^3 :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_id.pow 3)))).mem_nhds hpos
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.S1_4_3.rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> filter_upwards [hF.2, hposN] with w hw hp <;>
      simp [Defined, eval, Interp.real, hm, h2, h3, hw, hp.le, Real.sqrt_ne_zero'.mpr hp]
  · exact Eventually.of_forall fun w => by
      simp [Rubi.S1_4_3.rule49_nondegenerate, Defined, eval, Interp.real, recEnv, h3, hm, hd]
  · simp only [Rubi.S1_4_3.rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2', h3'⟩ := hΦ
    simp [Rubi.S1_4_3.rule49_nondegenerate, eval, Interp.real, recEnv, h2, h3, hm] at h1 h2' h3' ⊢
    apply (((h1.const_mul _).add (h2'.const_mul _)).add (h3'.const_mul _)).congr_deriv
    have hL := hF.2.self_of_nhds
    have hS := Real.sq_sqrt hpos.le
    field_simp [hd, hL, Real.sqrt_ne_zero'.mpr hpos]
    linear_combination (norm := ring1) -(env "d"^3) * hS

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c56_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_4_1.rule56 := by
  let sample := fun _:String => (1:K)
  have near : ∀ᶠ z in 𝓝 (1:K), 1+z≠0 :=
    (show ContinuousAt (fun z:K => 1+z) 1 by fun_prop).eventually_ne (by norm_num)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards [near] with z hz
    projectNum [Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,hz] 
  · projectNum [Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c56_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule56 := r141c56_sample _

theorem r141c56_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule56 := r141c56_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c56Nondeg_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_4_1.rule56_nondegenerate := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule56_nondegenerate,Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule56_nondegenerate,Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule56_nondegenerate,Rubi.S1_4_1.rule56,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c56Nondeg_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule56_nondegenerate := r141c56Nondeg_sample _

theorem r141c56Nondeg_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule56_nondegenerate := r141c56Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c57_sample  : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule57 := by
  let sample := fun s:String => if s="a" ∨ s="n" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule57,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule57,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule57,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c57_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule57 := r141c57_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c66_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_4_1.rule66 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule66,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule66,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule66,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c66_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule66 := r141c66_sample _

theorem r141c66_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule66 := r141c66_sample _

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
  · projectNum [Rubi.S1_4_1.rule42,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule42,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule42,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c42_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule42 := r141c42_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c43_sample  : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule43 := by
  let sample := fun s:String => if s="b1" ∨ s="b2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule43,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule43,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule43,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c43_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule43 := r141c43_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c46_sample  : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule46 := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule46,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule46,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule46,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c46_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule46 := r141c46_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c52_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule52 := by
  let sample := fun _:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c52_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule52 := r141c52_sample _

theorem r141c52_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule52 := r141c52_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c52Nondeg_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule52_nondegenerate := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule52_nondegenerate,Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule52_nondegenerate,Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule52_nondegenerate,Rubi.S1_4_1.rule52,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c52Nondeg_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule52_nondegenerate := r141c52Nondeg_sample _

theorem r141c52Nondeg_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule52_nondegenerate := r141c52Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c53_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule53 := by
  let sample := fun s:String => if s="c" then -2 else if s="a" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c53_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule53 := r141c53_sample _

theorem r141c53_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule53 := r141c53_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c53Nondeg_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule53_nondegenerate := by
  let sample := fun s:String => if s="c" then -2 else if s="a" then 2 else if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule53_nondegenerate,Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule53_nondegenerate,Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule53_nondegenerate,Rubi.S1_4_1.rule53,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c53Nondeg_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule53_nondegenerate := r141c53Nondeg_sample _

theorem r141c53Nondeg_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule53_nondegenerate := r141c53Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c55_sample [CharZero K] (I : Interp K) : lp48AlgebraWitnesses_Active I Rubi.S1_4_1.rule55 := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule55,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule55,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule55,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c55_real_active : lp48AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule55 := r141c55_sample _

theorem r141c55_complex_active : lp48AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule55 := r141c55_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c34_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_4_1.rule34 := by
  let sample := fun s:String => if s="v" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c34_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule34 := r141c34_sample _

theorem r141c34_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule34 := r141c34_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c34Nondeg_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_4_1.rule34_nondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule34_nondegenerate,Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule34_nondegenerate,Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule34_nondegenerate,Rubi.S1_4_1.rule34,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c34Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule34_nondegenerate := r141c34Nondeg_sample _

theorem r141c34Nondeg_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule34_nondegenerate := r141c34Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c2_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_4_1.rule2 := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c2_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule2 := r141c2_sample _

theorem r141c2_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule2 := r141c2_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c2Nondeg_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_4_1.rule2_nondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule2_nondegenerate,Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_4_1.rule2_nondegenerate,Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_4_1.rule2_nondegenerate,Rubi.S1_4_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c2Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule2_nondegenerate := r141c2Nondeg_sample _

theorem r141c2Nondeg_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_4_1.rule2_nondegenerate := r141c2Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c16_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule16 := by
  let sample := fun s:String => if s="m" then -1 else if s="b" then 1 else if s="A" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c16_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule16 := r141c16_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c16Nondeg_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule16_nondegenerate := by
  let sample := fun s:String => if s="m" then -1 else if s="b" then 1 else if s="A" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule16_nondegenerate,Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule16_nondegenerate,Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule16_nondegenerate,Rubi.S1_4_1.rule16,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c16Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule16_nondegenerate := r141c16Nondeg_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r141c18_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule18 := by
  let sample := fun s:String => if s="d" ∨ s="p" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="j" ∨ s="n" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_4_1.rule18,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_4_1.rule18,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_4_1.rule18,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r141c18_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_4_1.rule18 := r141c18_sample

end

end OSR.Toolkit
