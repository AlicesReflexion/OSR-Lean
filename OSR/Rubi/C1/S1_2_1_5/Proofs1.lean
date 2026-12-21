module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp48AlgebraKernels
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Proofs1
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.C1.S1_2_1_4.Stated
public import OSR.Rubi.C1.S1_2_1_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.IntegrationRec297
public import OSR.Toolkit.IntegrationRec299
public import OSR.Toolkit.IntegrationRec53
public import OSR.Toolkit.IntegrationRec54
public import OSR.Toolkit.Lp48AlgebraNecessity
public import OSR.Toolkit.Lp50AlgebraProofs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_1_5
public import OSR.Toolkit.Syntax.Lp50AlgebraWitnesses

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_5

section
open OSR OSR.Calculus

def rule3_nondegenerate : CRule := {rule3 with
  id := rule3.id ++ "_nondegenerate", conditions := rule3.conditions ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

def rule4_nondegenerate : CRule := {rule4 with
  id := rule4.id ++ "_nondegenerate", conditions := rule4.conditions ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1212c1_necessary (I : Interp K) (env : String → K) :
    Defined I env S1_2_1_2.rule1.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Toolkit.r1211c1_necessary I env

theorem r1213c4_necessary (I : Interp K) (env : String → K) :
    Defined I env S1_2_1_3.rule4.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Toolkit.r1211c1_necessary I env

theorem r1214c1_necessary (I : Interp K) (env : String → K) :
    Defined I env S1_2_1_4.rule1.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Toolkit.r1211c1_necessary I env

theorem r1215c3_necessary (I : Interp K) (env : String → K) :
    Defined I env rule3.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Toolkit.r1211c1_necessary I env

theorem r1215c3Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule3_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule3_nondegenerate,rule3,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,Cond.Holds] at rel
  have guard := gs rule3_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule3_nondegenerate,rule3,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule3_nondegenerate,rule3,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule3_nondegenerate,rule3,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule3_nondegenerate,rule3,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hp,hq] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rule3_nondegenerate,rule3,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hp,hq,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1215c3Nondeg_weighted _)

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1215c3Nondeg_weighted _)

theorem r1215c4_necessary (I : Interp K) (env : String → K) :
    Defined I env rule4.result → env "c" ≠ 0 ∨ env "p" = 0 :=
  Toolkit.r1211c1_necessary I env

theorem r1215c4Nondeg_weighted [CharZero K] (I : Interp K) :
    WeightedStep I rule4_nondegenerate.conditions rule4_nondegenerate.body rule4_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule4_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,Cond.Holds] at rel
  have guard := gs rule4_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,Cond.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hp,hq] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hp,hq,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1215c4Nondeg_weighted _)

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1215c4Nondeg_weighted _)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1215c3_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then rule3.integrals[0].2 else rule3.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [rule3,Defined,eval,Cond.Holds,sample,S1_2_1_2.castN1,S1_2_1_2.cast0,S1_2_1_2.cast1,S1_2_1_2.cast2,S1_2_1_2.cast3,S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [rule3,Defined,eval,Cond.Holds,sample,S1_2_1_2.castN1,S1_2_1_2.cast0,S1_2_1_2.cast1,S1_2_1_2.cast2,S1_2_1_2.cast3,S1_2_1_2.cast4] at *
  · intro j mem
    simp [rule3] at mem
    rcases mem with rfl
    simpa [slope,rule3] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [rule3,Defined,eval,Cond.Holds,sample,S1_2_1_2.castN1,S1_2_1_2.cast0,S1_2_1_2.cast1,S1_2_1_2.cast2,S1_2_1_2.cast3,S1_2_1_2.cast4,recEnv]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule3_counterexample_real : ¬rule3.Holds .real := r1215c3_failure _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule3_counterexample_complex : ¬rule3.Holds .complex := r1215c3_failure _

theorem r1215c4_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  let sample := fun s:String => if s="b" ∨ s="c" then 0 else (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (1:K)) (if hole="I1" then rule4.integrals[0].2 else rule4.integrals[0].2)
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [rule4,Defined,eval,Cond.Holds,sample,S1_2_1_2.castN1,S1_2_1_2.cast0,S1_2_1_2.cast1,S1_2_1_2.cast2,S1_2_1_2.cast3,S1_2_1_2.cast4]
  ·
    filter_upwards with z
    projectNum [rule4,Defined,eval,Cond.Holds,sample,S1_2_1_2.castN1,S1_2_1_2.cast0,S1_2_1_2.cast1,S1_2_1_2.cast2,S1_2_1_2.cast3,S1_2_1_2.cast4] at *
  · intro j mem
    simp [rule4] at mem
    rcases mem with rfl
    simpa [slope,rule4] using (hasDerivAt_id (1:K)).const_mul _
  · projectNum [rule4,Defined,eval,Cond.Holds,sample,S1_2_1_2.castN1,S1_2_1_2.cast0,S1_2_1_2.cast1,S1_2_1_2.cast2,S1_2_1_2.cast3,S1_2_1_2.cast4,recEnv]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule4_counterexample_real : ¬rule4.Holds .real := r1215c4_failure _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule4_counterexample_complex : ¬rule4.Holds .complex := r1215c4_failure _

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with b = 3, d = -2, e = -2, p = 2 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR3.r62_counterexample_real). -/
theorem rule32_counterexample_real : ¬ rule32.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule32.conditions rule32.body rule32.result rule32.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (3 : ℝ) else if s = "d" then (-2 : ℝ) else if s = "e" then (-2 : ℝ) else if s = "p" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule32, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule32, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule32.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (3 : ℝ) else if s = "d" then (-2 : ℝ) else if s = "e" then (-2 : ℝ) else if s = "p" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule32, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule32, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx18.rubi1216r23_counterexample_complex). -/
theorem rule33_counterexample_complex : ¬ rule33.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule33.conditions rule33.body rule33.result rule33.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "e" then ((1 : ℂ) / 2) else if s = "p" then (3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "e" then ((1 : ℂ) / 2) else if s = "p" then (3 : ℂ) else 0) (1 : ℂ) rule33.body (by simp [rule33, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule33, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule33.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "e" then ((1 : ℂ) / 2) else if s = "p" then (3 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule33, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule33, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule33, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx18.rubi1216r17_counterexample_complex). -/
theorem rule27_counterexample_complex : ¬ rule27.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule27.conditions rule27.body rule27.result rule27.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "e" then (-3 : ℂ) else if s = "p" then (-2 : ℂ) else if s = "q" then (4 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "e" then (-3 : ℂ) else if s = "p" then (-2 : ℂ) else if s = "q" then (4 : ℂ) else 0) (1 : ℂ) rule27.body (by simp [rule27, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule27, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule27.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" then ((1 : ℂ) / 2) else if s = "e" then (-3 : ℂ) else if s = "p" then (-2 : ℂ) else if s = "q" then (4 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule27, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule27, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx18.rubi1216r22_counterexample_complex). -/
theorem rule32_listRule22Section1_2_1_6_counterexample_complex : ¬ rule32_listRule22Section1_2_1_6.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule32_listRule22Section1_2_1_6.conditions rule32_listRule22Section1_2_1_6.body rule32_listRule22Section1_2_1_6.result rule32_listRule22Section1_2_1_6.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (2 : ℂ) else if s = "e" then (1 : ℂ) else if s = "g" then (4 : ℂ) else if s = "p" then (2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (2 : ℂ) else if s = "e" then (1 : ℂ) else if s = "g" then (4 : ℂ) else if s = "p" then (2 : ℂ) else 0) (1 : ℂ) rule32_listRule22Section1_2_1_6.body (by simp [rule32_listRule22Section1_2_1_6, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule32_listRule22Section1_2_1_6, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule32_listRule22Section1_2_1_6.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (2 : ℂ) else if s = "e" then (1 : ℂ) else if s = "g" then (4 : ℂ) else if s = "p" then (2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule32_listRule22Section1_2_1_6, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule32_listRule22Section1_2_1_6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule32_listRule22Section1_2_1_6, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx3.r62_counterexample_complex). -/
theorem rule32_counterexample_complex : ¬ rule32.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule32.conditions rule32.body rule32.result rule32.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (3 : ℂ) else if s = "d" then (-2 : ℂ) else if s = "e" then (-2 : ℂ) else if s = "p" then (2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (3 : ℂ) else if s = "d" then (-2 : ℂ) else if s = "e" then (-2 : ℂ) else if s = "p" then (2 : ℂ) else 0) (1 : ℂ) rule32.body (by simp [rule32, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_2.lp62Cx3_cx_sqrt_eq_zero, S1_2.lp62Cx3_cx_sqrt_one, S1_2.lp62Cx3_cx_sqrt_2, S1_2.lp62Cx3_cx_sqrt_inv_2, S1_2.lp62Cx3_cx_sqrt_3, S1_2.lp62Cx3_cx_sqrt_inv_3, S1_2.lp62Cx3_cx_sqrt_4, S1_2.lp62Cx3_cx_sqrt_inv_4, S1_2.lp62Cx3_cx_sqrt_5, S1_2.lp62Cx3_cx_sqrt_inv_5, S1_2.lp62Cx3_cx_sqrt_6, S1_2.lp62Cx3_cx_sqrt_inv_6, S1_2.lp62Cx3_cx_sqrt_7, S1_2.lp62Cx3_cx_sqrt_inv_7, S1_2.lp62Cx3_cx_sqrt_8, S1_2.lp62Cx3_cx_sqrt_inv_8, S1_2.lp62Cx3_cx_sqrt_9, S1_2.lp62Cx3_cx_sqrt_inv_9, S1_2.lp62Cx3_cx_sqrt_10, S1_2.lp62Cx3_cx_sqrt_inv_10, S1_2.lp62Cx3_cx_sqrt_11, S1_2.lp62Cx3_cx_sqrt_inv_11, S1_2.lp62Cx3_cx_sqrt_12, S1_2.lp62Cx3_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_2.lp62Cx3_cx_sqrt_eq_zero, S1_2.lp62Cx3_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_2.lp62Cx3_cx_sqrt_2, S1_2.lp62Cx3_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_2.lp62Cx3_cx_sqrt_3, S1_2.lp62Cx3_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_2.lp62Cx3_cx_sqrt_4, S1_2.lp62Cx3_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_2.lp62Cx3_cx_sqrt_5, S1_2.lp62Cx3_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_2.lp62Cx3_cx_sqrt_6, S1_2.lp62Cx3_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_2.lp62Cx3_cx_sqrt_7, S1_2.lp62Cx3_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_2.lp62Cx3_cx_sqrt_8, S1_2.lp62Cx3_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_2.lp62Cx3_cx_sqrt_9, S1_2.lp62Cx3_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_2.lp62Cx3_cx_sqrt_10, S1_2.lp62Cx3_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_2.lp62Cx3_cx_sqrt_11, S1_2.lp62Cx3_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_2.lp62Cx3_cx_sqrt_12, S1_2.lp62Cx3_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule32, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_2.lp62Cx3_cx_sqrt_eq_zero, S1_2.lp62Cx3_cx_sqrt_one, S1_2.lp62Cx3_cx_sqrt_2, S1_2.lp62Cx3_cx_sqrt_inv_2, S1_2.lp62Cx3_cx_sqrt_3, S1_2.lp62Cx3_cx_sqrt_inv_3, S1_2.lp62Cx3_cx_sqrt_4, S1_2.lp62Cx3_cx_sqrt_inv_4, S1_2.lp62Cx3_cx_sqrt_5, S1_2.lp62Cx3_cx_sqrt_inv_5, S1_2.lp62Cx3_cx_sqrt_6, S1_2.lp62Cx3_cx_sqrt_inv_6, S1_2.lp62Cx3_cx_sqrt_7, S1_2.lp62Cx3_cx_sqrt_inv_7, S1_2.lp62Cx3_cx_sqrt_8, S1_2.lp62Cx3_cx_sqrt_inv_8, S1_2.lp62Cx3_cx_sqrt_9, S1_2.lp62Cx3_cx_sqrt_inv_9, S1_2.lp62Cx3_cx_sqrt_10, S1_2.lp62Cx3_cx_sqrt_inv_10, S1_2.lp62Cx3_cx_sqrt_11, S1_2.lp62Cx3_cx_sqrt_inv_11, S1_2.lp62Cx3_cx_sqrt_12, S1_2.lp62Cx3_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_2.lp62Cx3_cx_sqrt_eq_zero, S1_2.lp62Cx3_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_2.lp62Cx3_cx_sqrt_2, S1_2.lp62Cx3_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_2.lp62Cx3_cx_sqrt_3, S1_2.lp62Cx3_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_2.lp62Cx3_cx_sqrt_4, S1_2.lp62Cx3_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_2.lp62Cx3_cx_sqrt_5, S1_2.lp62Cx3_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_2.lp62Cx3_cx_sqrt_6, S1_2.lp62Cx3_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_2.lp62Cx3_cx_sqrt_7, S1_2.lp62Cx3_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_2.lp62Cx3_cx_sqrt_8, S1_2.lp62Cx3_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_2.lp62Cx3_cx_sqrt_9, S1_2.lp62Cx3_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_2.lp62Cx3_cx_sqrt_10, S1_2.lp62Cx3_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_2.lp62Cx3_cx_sqrt_11, S1_2.lp62Cx3_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_2.lp62Cx3_cx_sqrt_12, S1_2.lp62Cx3_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule32.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (3 : ℂ) else if s = "d" then (-2 : ℂ) else if s = "e" then (-2 : ℂ) else if s = "p" then (2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule32, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_2.lp62Cx3_cx_sqrt_eq_zero, S1_2.lp62Cx3_cx_sqrt_one, S1_2.lp62Cx3_cx_sqrt_2, S1_2.lp62Cx3_cx_sqrt_inv_2, S1_2.lp62Cx3_cx_sqrt_3, S1_2.lp62Cx3_cx_sqrt_inv_3, S1_2.lp62Cx3_cx_sqrt_4, S1_2.lp62Cx3_cx_sqrt_inv_4, S1_2.lp62Cx3_cx_sqrt_5, S1_2.lp62Cx3_cx_sqrt_inv_5, S1_2.lp62Cx3_cx_sqrt_6, S1_2.lp62Cx3_cx_sqrt_inv_6, S1_2.lp62Cx3_cx_sqrt_7, S1_2.lp62Cx3_cx_sqrt_inv_7, S1_2.lp62Cx3_cx_sqrt_8, S1_2.lp62Cx3_cx_sqrt_inv_8, S1_2.lp62Cx3_cx_sqrt_9, S1_2.lp62Cx3_cx_sqrt_inv_9, S1_2.lp62Cx3_cx_sqrt_10, S1_2.lp62Cx3_cx_sqrt_inv_10, S1_2.lp62Cx3_cx_sqrt_11, S1_2.lp62Cx3_cx_sqrt_inv_11, S1_2.lp62Cx3_cx_sqrt_12, S1_2.lp62Cx3_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_2.lp62Cx3_cx_sqrt_eq_zero, S1_2.lp62Cx3_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_2.lp62Cx3_cx_sqrt_2, S1_2.lp62Cx3_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_2.lp62Cx3_cx_sqrt_3, S1_2.lp62Cx3_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_2.lp62Cx3_cx_sqrt_4, S1_2.lp62Cx3_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_2.lp62Cx3_cx_sqrt_5, S1_2.lp62Cx3_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_2.lp62Cx3_cx_sqrt_6, S1_2.lp62Cx3_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_2.lp62Cx3_cx_sqrt_7, S1_2.lp62Cx3_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_2.lp62Cx3_cx_sqrt_8, S1_2.lp62Cx3_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_2.lp62Cx3_cx_sqrt_9, S1_2.lp62Cx3_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_2.lp62Cx3_cx_sqrt_10, S1_2.lp62Cx3_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_2.lp62Cx3_cx_sqrt_11, S1_2.lp62Cx3_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_2.lp62Cx3_cx_sqrt_12, S1_2.lp62Cx3_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule32, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_2.lp62Cx3_cx_sqrt_eq_zero, S1_2.lp62Cx3_cx_sqrt_one, S1_2.lp62Cx3_cx_sqrt_2, S1_2.lp62Cx3_cx_sqrt_inv_2, S1_2.lp62Cx3_cx_sqrt_3, S1_2.lp62Cx3_cx_sqrt_inv_3, S1_2.lp62Cx3_cx_sqrt_4, S1_2.lp62Cx3_cx_sqrt_inv_4, S1_2.lp62Cx3_cx_sqrt_5, S1_2.lp62Cx3_cx_sqrt_inv_5, S1_2.lp62Cx3_cx_sqrt_6, S1_2.lp62Cx3_cx_sqrt_inv_6, S1_2.lp62Cx3_cx_sqrt_7, S1_2.lp62Cx3_cx_sqrt_inv_7, S1_2.lp62Cx3_cx_sqrt_8, S1_2.lp62Cx3_cx_sqrt_inv_8, S1_2.lp62Cx3_cx_sqrt_9, S1_2.lp62Cx3_cx_sqrt_inv_9, S1_2.lp62Cx3_cx_sqrt_10, S1_2.lp62Cx3_cx_sqrt_inv_10, S1_2.lp62Cx3_cx_sqrt_11, S1_2.lp62Cx3_cx_sqrt_inv_11, S1_2.lp62Cx3_cx_sqrt_12, S1_2.lp62Cx3_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_2.lp62Cx3_cx_sqrt_eq_zero, S1_2.lp62Cx3_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_2.lp62Cx3_cx_sqrt_2, S1_2.lp62Cx3_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_2.lp62Cx3_cx_sqrt_3, S1_2.lp62Cx3_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_2.lp62Cx3_cx_sqrt_4, S1_2.lp62Cx3_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_2.lp62Cx3_cx_sqrt_5, S1_2.lp62Cx3_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_2.lp62Cx3_cx_sqrt_6, S1_2.lp62Cx3_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_2.lp62Cx3_cx_sqrt_7, S1_2.lp62Cx3_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_2.lp62Cx3_cx_sqrt_8, S1_2.lp62Cx3_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_2.lp62Cx3_cx_sqrt_9, S1_2.lp62Cx3_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_2.lp62Cx3_cx_sqrt_10, S1_2.lp62Cx3_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_2.lp62Cx3_cx_sqrt_11, S1_2.lp62Cx3_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_2.lp62Cx3_cx_sqrt_12, S1_2.lp62Cx3_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_1_6_r17 with non-degeneracy conditions (numerically checked) -/
def rule27_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r17_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "c")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")) (.var "e")) (.var "q"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.var "h")) (.var "f")) (.var "q"))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "c")) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "p", "q"]
  conditions := [.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12144
  description := "RUBI 1.2.1.6 #17"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:17" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#17"

/-- integration.rubi_1_2_1_6_r22 with non-degeneracy conditions (numerically checked) -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r22_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)]
  priority := 12166
  description := "RUBI 1.2.1.6 #22"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#22"

/-- integration.rubi_1_2_1_6_r23 with non-degeneracy conditions (numerically checked) -/
def rule33_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r23_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "h")) (.var "e")) (.var "p")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.var "e")) (.var "p")) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)]
  priority := 12109
  description := "RUBI 1.2.1.6 #23"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:23" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#23"

/-- rubi_1_2_1_6_r8 with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r8_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "c", "d", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9010
  description := "rubi_1_2_1_6_r8 with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:8" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#8"

/-- rubi_1_2_1_6_r7 with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "b", "c", "d", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9024
  description := "rubi_1_2_1_6_r7 with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#7"

/-- rubi_1_2_1_6_r6 with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r6_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9033
  description := "rubi_1_2_1_6_r6 with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:6" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#6"

/-- rubi_1_2_1_6_r5 with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9066
  description := "rubi_1_2_1_6_r5 with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#5"

/-- rubi_1_2_1_6_r10 with NeQ[e, 0]; NeQ[f, 0] (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r10_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["a", "c", "e", "f", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 9082
  description := "rubi_1_2_1_6_r10 with NeQ[e, 0]; NeQ[f, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#10"

/-- rubi_1_2_1_6_r9 with NeQ[e, 0]; NeQ[f, 0] (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_6_r9_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q")))))]
  independent := ["a", "b", "c", "e", "f", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 9113
  description := "rubi_1_2_1_6_r9 with NeQ[e, 0]; NeQ[f, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:9" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#9"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Linearity: `(g + h x)(…) = g (…) + h x (…)`. -/
theorem splitQuadratic_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule23.conditions rule23.body rule23.result
      rule23.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule23, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp only [rule23, Defined] at hw ⊢
      exact ⟨hw.1.2, hw.2⟩
    · filter_upwards [hF] with w hw
      simp only [rule23, Defined] at hw ⊢
      exact ⟨⟨trivial, hw.1.2⟩, hw.2⟩
  · exact Eventually.of_forall fun _ => by simp [rule23, Defined]
  · simp only [rule23, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule23.integrals.map (·.1)) Φ "x" w)
        rule23.result) = fun w => env "g" * Φ "I1" w + env "h" * Φ "I2" w := by
      funext w
      simp [rule23, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule23, eval]
    ring

theorem rule23_real : rule23.Holds .real := splitQuadratic_holds Interp.real

theorem rule23_complex : rule23.Holds .complex :=
  splitQuadratic_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at f = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r10_counterexample_real and rubi1216r10_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule20_counterexample_real : ¬ rule20.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule20.conditions rule20.body rule20.result rule20.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "f" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [rule20, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule20, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule20.integrals[0]!, by simp [rule20], ?_⟩
  intro h
  simp [rule20, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at f = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r10_counterexample_real and rubi1216r10_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule20_counterexample_complex : ¬ rule20.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule20.conditions rule20.body rule20.result rule20.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "f" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [rule20, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule20, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule20.integrals[0]!, by simp [rule20], ?_⟩
  intro h
  simp [rule20, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1, f = 1, g = 1, h = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r5_counterexample_real and rubi1216r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule7_counterexample_real : ¬ rule7.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule7.conditions rule7.body rule7.result rule7.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule7, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule7, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule7.integrals[0]!, by simp [rule7], ?_⟩
  intro h
  simp [rule7, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1, f = 1, g = 1, h = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r5_counterexample_real and rubi1216r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule7_counterexample_complex : ¬ rule7.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule7.conditions rule7.body rule7.result rule7.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule7, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule7, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule7.integrals[0]!, by simp [rule7], ?_⟩
  intro h
  simp [rule7, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at e = 1, f = 1, g = 1, h = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r6_counterexample_real and rubi1216r6_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule8_counterexample_real : ¬ rule8.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule8.conditions rule8.body rule8.result rule8.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule8, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule8, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule8.integrals[0]!, by simp [rule8], ?_⟩
  intro h
  simp [rule8, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at e = 1, f = 1, g = 1, h = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r6_counterexample_real and rubi1216r6_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule8_counterexample_complex : ¬ rule8.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule8.conditions rule8.body rule8.result rule8.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule8, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule8, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule8.integrals[0]!, by simp [rule8], ?_⟩
  intro h
  simp [rule8, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at d = 1, f = 1, g = 1, h = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r7_counterexample_real and rubi1216r7_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule9_counterexample_real : ¬ rule9.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule9.conditions rule9.body rule9.result rule9.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "d" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule9, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule9, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule9.integrals[0]!, by simp [rule9], ?_⟩
  intro h
  simp [rule9, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at d = 1, f = 1, g = 1, h = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r7_counterexample_real and rubi1216r7_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule9_counterexample_complex : ¬ rule9.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule9.conditions rule9.body rule9.result rule9.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "d" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule9, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule9, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule9.integrals[0]!, by simp [rule9], ?_⟩
  intro h
  simp [rule9, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at f = 1, g = 1, h = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r8_counterexample_real and rubi1216r8_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule10_counterexample_real : ¬ rule10.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule10.conditions rule10.body rule10.result rule10.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule10, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule10, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule10.integrals[0]!, by simp [rule10], ?_⟩
  intro h
  simp [rule10, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at f = 1, g = 1, h = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r8_counterexample_real and rubi1216r8_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule10_counterexample_complex : ¬ rule10.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule10.conditions rule10.body rule10.result rule10.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule10, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule10, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule10.integrals[0]!, by simp [rule10], ?_⟩
  intro h
  simp [rule10, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 1, f = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r9_counterexample_real and rubi1216r9_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule19_counterexample_real : ¬ rule19.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule19.conditions rule19.body rule19.result rule19.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "f" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [rule19, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule19, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule19.integrals[0]!, by simp [rule19], ?_⟩
  intro h
  simp [rule19, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 1, f = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1216r9_counterexample_real and rubi1216r9_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule19_counterexample_complex : ¬ rule19.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule19.conditions rule19.body rule19.result rule19.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "f" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [rule19, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule19, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule19.integrals[0]!, by simp [rule19], ?_⟩
  intro h
  simp [rule19, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at e = 1/2, p = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1216r23_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule33_counterexample_real : ¬ rule33.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule33.conditions rule33.body rule33.result rule33.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "e" then ((1 : ℝ) / 2) else if s = "p" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule33, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule33, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule33.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "e" then ((1 : ℝ) / 2) else if s = "p" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule33, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule33, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule33, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at c = 1/2, e = -3, p = -2, q = 4 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1216r17_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule27_counterexample_real : ¬ rule27.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule27.conditions rule27.body rule27.result rule27.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "c" then ((1 : ℝ) / 2) else if s = "e" then (-3 : ℝ) else if s = "p" then (-2 : ℝ) else if s = "q" then (4 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule27, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule27, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule27.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" then ((1 : ℝ) / 2) else if s = "e" then (-3 : ℝ) else if s = "p" then (-2 : ℝ) else if s = "q" then (4 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule27, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule27, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at b = 2, e = 1, g = 4, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1216r22_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule32_listRule22Section1_2_1_6_counterexample_real : ¬ rule32_listRule22Section1_2_1_6.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule32_listRule22Section1_2_1_6.conditions rule32_listRule22Section1_2_1_6.body rule32_listRule22Section1_2_1_6.result rule32_listRule22Section1_2_1_6.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (2 : ℝ) else if s = "e" then (1 : ℝ) else if s = "g" then (4 : ℝ) else if s = "p" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule32_listRule22Section1_2_1_6, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule32_listRule22Section1_2_1_6, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule32_listRule22Section1_2_1_6.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (2 : ℝ) else if s = "e" then (1 : ℝ) else if s = "g" then (4 : ℝ) else if s = "p" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule32_listRule22Section1_2_1_6, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule32_listRule22Section1_2_1_6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule32_listRule22Section1_2_1_6, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule27_nondegenerate_real : rule27_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule27_nondegenerate.conditions rule27_nondegenerate.body
    rule27_nondegenerate.result rule27_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.integrationRec297_iv2R] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rule27_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule27_nondegenerate])
  have hn3_1 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_3 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.integrationRec297_iv2R] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec297_iv2R] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rule27_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hb2 : 0 < k := by
    have h := hc (.gt (.var "q") (.int 0)) (by simp [rule27_nondegenerate])
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkk]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule27_nondegenerate.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec297_iv2R] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emm1, emmk1, Toolkit.integrationRec297_iv2R] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule27_nondegenerate, Defined, eval, recEnv, Interp.real, hkk, emm1, Toolkit.integrationRec297_ivm1R,
        Toolkit.integrationRec297_iv2R] at h hn0 hn3_1 hn3_2 hn3_3 ⊢
    tauto
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1)) *
        ((((((env "g" * env "c") * env "d") * ((2 * env "p") + 3)) +
        (((((-1) * env "a") * env "h") * env "e") * env "q")) +
        (((((env "g" * env "c") * env "e") * (((2 * env "p") + env "q") + 3)) +
        ((((((-1) * env "a") * 2) * env "h") * env "f") * env "q")) * t)) +
        ((((env "g" * env "c") * env "f") * (((2 * env "p") + (2 * env "q")) + 3)) *
        (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emm1, emmk1, Toolkit.integrationRec297_iv2R, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule27_nondegenerate.result) =
            fun w => (((((env "a" * env "h") + ((((-1) * env "g") * env "c") * w)) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k)) *
            ((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹) +
            (2 * ((((4 * env "a") * env "c") * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule27_nondegenerate, eval, recEnv, Interp.real, hkk, emm1, Toolkit.integrationRec297_ivm1R, Toolkit.integrationRec297_iv2R,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule27_nondegenerate.body =
        (((env "a" + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rule27_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.integrationRec297_iv2R]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((env "a" *
        env "h"))).add ((hasDerivAt_const t ((((-1) * env "g") *
        env "c"))).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_3c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_3
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb2 (by omega)
      · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := Toolkit.integrationRec297_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := Toolkit.integrationRec297_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := Toolkit.integrationRec297_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule27_nondegenerate_complex : rule27_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule27_nondegenerate.conditions rule27_nondegenerate.body
    rule27_nondegenerate.result rule27_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.integrationRec297_iv2C] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rule27_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule27_nondegenerate])
  have hn3_1 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_3 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.integrationRec297_iv2C] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec297_iv2C] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rule27_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hb2 : 0 < k := by
    have h := hc (.gt (.var "q") (.int 0)) (by simp [rule27_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkk, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule27_nondegenerate.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule27_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec297_iv2C] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, emm1, emmk1, Toolkit.integrationRec297_iv2C] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule27_nondegenerate, Defined, eval, recEnv, Interp.complex, hkk, emm1, Toolkit.integrationRec297_ivm1C,
        Toolkit.integrationRec297_iv2C] at h hn0 hn3_1 hn3_2 hn3_3 ⊢
    tauto
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1)) *
        ((((((env "g" * env "c") * env "d") * ((2 * env "p") + 3)) +
        (((((-1) * env "a") * env "h") * env "e") * env "q")) +
        (((((env "g" * env "c") * env "e") * (((2 * env "p") + env "q") + 3)) +
        ((((((-1) * env "a") * 2) * env "h") * env "f") * env "q")) * t)) +
        ((((env "g" * env "c") * env "f") * (((2 * env "p") + (2 * env "q")) + 3)) *
        (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, emm1, emmk1, Toolkit.integrationRec297_iv2C, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule27_nondegenerate.result) =
            fun w => (((((env "a" * env "h") + ((((-1) * env "g") * env "c") * w)) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (m + 1)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k)) *
            ((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹) +
            (2 * ((((4 * env "a") * env "c") * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule27_nondegenerate, eval, recEnv, Interp.complex, hkk, emm1, Toolkit.integrationRec297_ivm1C, Toolkit.integrationRec297_iv2C,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule27_nondegenerate.body =
        (((env "a" + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rule27_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec297_iv2C]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((env "a" *
        env "h"))).add ((hasDerivAt_const t ((((-1) * env "g") *
        env "c"))).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_3c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_3
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb2 (by omega)
      · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := Toolkit.integrationRec297_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := Toolkit.integrationRec297_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := Toolkit.integrationRec297_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule32_nondegenerate_real : rule32_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
    rule32_nondegenerate.result rule32_nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec299_iv2R,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule32_nondegenerate])
  have hn1 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec299_iv2R,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rule32_nondegenerate])
  have hn3 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec299_iv2R,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rule32_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rule32_nondegenerate])
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc4
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.integrationRec299_iv2R] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec299_iv2R] at h
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule32_nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule32_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule32_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec299_iv2R] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emmm1, Toolkit.integrationRec299_iv2R] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule32_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, emk1, Toolkit.integrationRec299_ivm1R,
        Toolkit.integrationRec299_iv2R] at h hn0 hn1 hn3 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m -
        1) * (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        (((((env "h" * env "p") * ((env "b" * env "d") + (((-1) * env "a") * env "e"))) +
        ((env "a" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((2 * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) +
        ((env "b" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * t)) +
        ((((env "h" * env "p") * ((env "c" * env "e") + (((-1) * env "b") * env "f"))) +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emmm1, Toolkit.integrationRec299_iv2R, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule32_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule32_nondegenerate.result) =
            fun w => (((env "h" * (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            ((-1) * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule32_nondegenerate, eval, recEnv, Interp.real, hkm, emk1, Toolkit.integrationRec299_ivm1R, Toolkit.integrationRec299_iv2R,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule32_nondegenerate.body =
        ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rule32_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.integrationRec299_iv2R]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn3
    have hn4_2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule32_nondegenerate_complex : rule32_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
    rule32_nondegenerate.result rule32_nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec299_iv2C,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule32_nondegenerate])
  have hn1 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec299_iv2C,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rule32_nondegenerate])
  have hn3 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec299_iv2C,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rule32_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rule32_nondegenerate])
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc4
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.integrationRec299_iv2C] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule32_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec299_iv2C] at h
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule32_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule32_nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule32_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec299_iv2C] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emmm1, Toolkit.integrationRec299_iv2C] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule32_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.integrationRec299_ivm1C,
        Toolkit.integrationRec299_iv2C] at h hn0 hn1 hn3 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rule32_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m -
        1) * (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        (((((env "h" * env "p") * ((env "b" * env "d") + (((-1) * env "a") * env "e"))) +
        ((env "a" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((2 * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) +
        ((env "b" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * t)) +
        ((((env "h" * env "p") * ((env "c" * env "e") + (((-1) * env "b") * env "f"))) +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emmm1, Toolkit.integrationRec299_iv2C, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule32_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule32_nondegenerate.result) =
            fun w => (((env "h" * (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            ((-1) * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule32_nondegenerate, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.integrationRec299_ivm1C, Toolkit.integrationRec299_iv2C,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule32_nondegenerate.body =
        ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rule32_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec299_iv2C]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn3
    have hn4_2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec299_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule33_nondegenerate_real : rule33_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
    rule33_nondegenerate.result rule33_nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec299_iv2R,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn2 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec299_iv2R,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rule33_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc3
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.integrationRec299_iv2R] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec299_iv2R] at h
  have hb1 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule33_nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule33_nondegenerate.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec299_iv2R] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emmm1, Toolkit.integrationRec299_iv2R] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule33_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, emk1, Toolkit.integrationRec299_ivm1R,
        Toolkit.integrationRec299_iv2R] at h hn0 hn2 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        ((((((env "a" * env "h") * env "e") * env "p") +
        ((((-1) * env "a") * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((-2) * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) *
        t)) + (((-1) *
        ((((env "h" * env "c") * env "e") * env "p") +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1)))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emmm1, Toolkit.integrationRec299_iv2R, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule33_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule33_nondegenerate.result) =
            fun w => (((env "h" * ((env "a" + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            (1 * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule33_nondegenerate, eval, recEnv, Interp.real, hkm, emk1, Toolkit.integrationRec299_ivm1R, Toolkit.integrationRec299_iv2R,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule33_nondegenerate.body =
        (((env "a" + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rule33_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.integrationRec299_iv2R]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn2
    have hn3_2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule33_nondegenerate_complex : rule33_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
    rule33_nondegenerate.result rule33_nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec299_iv2C,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn2 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec299_iv2C,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rule33_nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc3
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.integrationRec299_iv2C] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec299_iv2C] at h
  have hb1 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule33_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule33_nondegenerate.body →
      (m < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule33_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec299_iv2C] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emmm1, Toolkit.integrationRec299_iv2C] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule33_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.integrationRec299_ivm1C,
        Toolkit.integrationRec299_iv2C] at h hn0 hn2 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        ((((((env "a" * env "h") * env "e") * env "p") +
        ((((-1) * env "a") * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((-2) * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) *
        t)) + (((-1) *
        ((((env "h" * env "c") * env "e") * env "p") +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1)))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emmm1, Toolkit.integrationRec299_iv2C, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule33_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule33_nondegenerate.result) =
            fun w => (((env "h" * ((env "a" + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            (1 * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule33_nondegenerate, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.integrationRec299_ivm1C, Toolkit.integrationRec299_iv2C,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule33_nondegenerate.body =
        (((env "a" + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rule33_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec299_iv2C]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn2
    have hn3_2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "c" * (t) ^ 2))) ^ m =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "c" * (t) ^ 2))) ^ (m + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := Toolkit.integrationRec299_zsplit ((env "a" + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec299_zsplit (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem zpow_succ_of (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

theorem toInt?_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

/-- **1.2.1.6 #5** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + e x + f x^2)` is `(d g/a + f h x/c) (a + b x + c x^2)`. -/
theorem rubi1216r5Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 - env "b"*env "g"*env "h" + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 - env "a"*env "c"*env "e"*env "g"*env "h" + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "e"*w + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "e"*w + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w + w^2*(env "a"*env "c"*env "e"*env "h" - env "c"^2*env "d"*env "g")) * h1 + (-env "a"*env "h"*w + w^2*(-env "b"*env "h" + env "c"*env "g")) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "b"*w + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "b"*w + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule7_nondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "e"*w + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec53_toInt?_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rule7_nondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rule7_nondegenerate, Defined, eval, recEnv]
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule7_nondegenerate.integrals.map (·.1)) Φ "x" w) rule7_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rule7_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "b"*t + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "b"*t + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "e"*t + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "b"*t + env "c"*t^2) ^ (k + q) = (env "a" + env "b"*t + env "c"*t^2) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ q := zpow_add' hz
    simp [rule7_nondegenerate, eval, hkm, hkp, hkmp, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two]
    rw [e2]
    linear_combination (-(env "a" + env "b"*t + env "c"*t^2) ^ q) * e1

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real :=
  rubi1216r5Nondeg_holds Interp.real

theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex :=
  rubi1216r5Nondeg_holds Interp.complex

/-- **1.2.1.6 #6** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + e x + f x^2)` is `(d g/a + f h x/c) (a + c x^2)`. -/
theorem rubi1216r6Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule8_nondegenerate.conditions rule8_nondegenerate.body rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rule8_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 - env "a"*env "c"*env "e"*env "g"*env "h" + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rule8_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "e"*w + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "e"*w + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w + w^2*(env "a"*env "c"*env "e"*env "h" - env "c"^2*env "d"*env "g")) * h1 + (-env "a"*env "h"*w + env "c"*env "g"*w^2) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule8_nondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "e"*w + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rule8_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec53_toInt?_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rule8_nondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rule8_nondegenerate, Defined, eval, recEnv]
  · simp only [rule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule8_nondegenerate.integrals.map (·.1)) Φ "x" w) rule8_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rule8_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "e"*t + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "c"*t^2) ^ (k + q) = (env "a" + env "c"*t^2) ^ k * (env "a" + env "c"*t^2) ^ q := zpow_add' hz
    simp [rule8_nondegenerate, eval, hkm, hkp, hkmp, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two]
    rw [e2]
    linear_combination (-(env "a" + env "c"*t^2) ^ q) * e1

theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real :=
  rubi1216r6Nondeg_holds Interp.real

theorem rule8_nondegenerate_complex : rule8_nondegenerate.Holds .complex :=
  rubi1216r6Nondeg_holds Interp.complex

/-- **1.2.1.6 #7** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + f x^2)` is `(d g/a + f h x/c) (a + b x + c x^2)`. -/
theorem rubi1216r7Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 - env "b"*env "g"*env "h" + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w - env "c"^2*env "d"*env "g"*w^2) * h1 + (-env "a"*env "h"*w + w^2*(-env "b"*env "h" + env "c"*env "g")) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "b"*w + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "b"*w + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule9_nondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec53_toInt?_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rule9_nondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rule9_nondegenerate, Defined, eval, recEnv]
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule9_nondegenerate.integrals.map (·.1)) Φ "x" w) rule9_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rule9_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "b"*t + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "b"*t + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "b"*t + env "c"*t^2) ^ (k + q) = (env "a" + env "b"*t + env "c"*t^2) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ q := zpow_add' hz
    simp [rule9_nondegenerate, eval, hkm, hkp, hkmp, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two]
    rw [e2]
    linear_combination (-(env "a" + env "b"*t + env "c"*t^2) ^ q) * e1

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real :=
  rubi1216r7Nondeg_holds Interp.real

theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex :=
  rubi1216r7Nondeg_holds Interp.complex

/-- **1.2.1.6 #8** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + f x^2)` is `(d g/a + f h x/c) (a + c x^2)`. -/
theorem rubi1216r8Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule10_nondegenerate.conditions rule10_nondegenerate.body rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rule10_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rule10_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w - env "c"^2*env "d"*env "g"*w^2) * h1 + (-env "a"*env "h"*w + env "c"*env "g"*w^2) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule10_nondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rule10_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec53_toInt?_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rule10_nondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rule10_nondegenerate, Defined, eval, recEnv]
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule10_nondegenerate.integrals.map (·.1)) Φ "x" w) rule10_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rule10_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "c"*t^2) ^ (k + q) = (env "a" + env "c"*t^2) ^ k * (env "a" + env "c"*t^2) ^ q := zpow_add' hz
    simp [rule10_nondegenerate, eval, hkm, hkp, hkmp, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two]
    rw [e2]
    linear_combination (-(env "a" + env "c"*t^2) ^ q) * e1

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real :=
  rubi1216r8Nondeg_holds Interp.real

theorem rule10_nondegenerate_complex : rule10_nondegenerate.Holds .complex :=
  rubi1216r8Nondeg_holds Interp.complex

/-- **1.2.1.6 #10** with `e ≠ 0` and `f ≠ 0`: `x (a + c x²) = (a/e + c x/f) (e x + f x²)`. -/
theorem rubi1216r10Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule20_nondegenerate.conditions rule20_nondegenerate.body rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule20_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rule20_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "c" * env "e" ^ 2 + env "a" * env "f" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0)) (by simp [rule20_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec53_toInt?_two] at h
    linear_combination h
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hfi : env "f" * (env "f")⁻¹ = 1 := mul_inv_cancel₀ hf
  have hQ : ∀ w : 𝕜, w * (env "a" + env "c" * w ^ 2) = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) * (env "e" * w + env "f" * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "e")⁻¹ * (env "f")⁻¹) * h1 +
      (-env "a" * w + w ^ 2 * env "c" * env "e" * (env "f")⁻¹) * hei +
      (-env "c" * w ^ 3 + w ^ 2 * env "a" * env "f" * (env "e")⁻¹) * hfi
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq' : env "q" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hkpq : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hp, hq']; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule20_nondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (k < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rule20_nondegenerate, Defined, eval, hkp, hkq, Toolkit.integrationRec53_toInt?_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rule20_nondegenerate.body →
      (k < 0 → (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) ≠ 0) ∧ (k + q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h2' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hB0 => ?_⟩
    by_cases hq : q < 0
    · exact h3' hq hB0
    · exact mul_ne_zero (h1' (by omega)) (h2' (by omega)) (by rw [hQ w, hB0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkp, hkpq, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two, he, hf]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rule20_nondegenerate, Defined, eval, recEnv]
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule20_nondegenerate.integrals.map (·.1)) Φ "x" w) rule20_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rule20_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "e" * t + env "f" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hB0 : (env "e" * t + env "f" * t ^ 2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) hB0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.1 (by omega)) (by rw [hQ t, hB0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hB0
    have e1 : t ^ k * (env "a" + env "c" * t ^ 2) ^ k = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * t) ^ k * (env "e" * t + env "f" * t ^ 2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "e" * t + env "f" * t ^ 2) ^ (k + q) = (env "e" * t + env "f" * t ^ 2) ^ k * (env "e" * t + env "f" * t ^ 2) ^ q := zpow_add' hz
    simp [rule20_nondegenerate, eval, hkp, hkq, hkpq, Toolkit.integrationRec53_toInt?_neg_one, Toolkit.integrationRec53_toInt?_two]
    rw [e2]
    linear_combination (-(env "e" * t + env "f" * t ^ 2) ^ q) * e1

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real :=
  rubi1216r10Nondeg_holds Interp.real

theorem rule20_nondegenerate_complex : rule20_nondegenerate.Holds .complex :=
  rubi1216r10Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.6 #9** with `e ≠ 0` and `f ≠ 0`: `x (a + b x + c x²) = (a/e + c x/f) (e x + f x²)`. -/
theorem rubi1216r9Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "c" * env "e" ^ 2 - env "b" * env "e" * env "f" + env "a" * env "f" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0)) (by simp [rule19_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two] at h
    linear_combination h
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hfi : env "f" * (env "f")⁻¹ = 1 := mul_inv_cancel₀ hf
  have hQ : ∀ w : 𝕜, w * (env "a" + env "b" * w + env "c" * w ^ 2) = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) * (env "e" * w + env "f" * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "e")⁻¹ * (env "f")⁻¹) * h1 +
      (-env "a" * w + w ^ 2 * env "c" * env "e" * (env "f")⁻¹ - env "b" * w ^ 2) * hei +
      (-env "c" * w ^ 3 + w ^ 2 * env "a" * env "f" * (env "e")⁻¹ - env "b" * w ^ 2 * env "e" * (env "e")⁻¹) * hfi
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq' : env "q" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hkpq : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hp, hq']; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule19_nondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (k < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rule19_nondegenerate, Defined, eval, hkp, hkq, Toolkit.integrationRec54_toInt?_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rule19_nondegenerate.body →
      (k < 0 → (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * w) ≠ 0) ∧ (k + q < 0 → (env "e" * w + env "f" * w ^ 2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h2' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hB0 => ?_⟩
    by_cases hq : q < 0
    · exact h3' hq hB0
    · exact mul_ne_zero (h1' (by omega)) (h2' (by omega)) (by rw [hQ w, hB0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkp, hkpq, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, he, hf]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rule19_nondegenerate, Defined, eval, recEnv]
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule19_nondegenerate.integrals.map (·.1)) Φ "x" w) rule19_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rule19_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "e" * t + env "f" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hB0 : (env "e" * t + env "f" * t ^ 2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) hB0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.1 (by omega)) (by rw [hQ t, hB0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hB0
    have e1 : t ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ k = (env "a" * (env "e")⁻¹ + env "c" * (env "f")⁻¹ * t) ^ k * (env "e" * t + env "f" * t ^ 2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "e" * t + env "f" * t ^ 2) ^ (k + q) = (env "e" * t + env "f" * t ^ 2) ^ k * (env "e" * t + env "f" * t ^ 2) ^ q := zpow_add' hz
    simp [rule19_nondegenerate, eval, hkp, hkq, hkpq, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two]
    rw [e2]
    linear_combination (-(env "e" * t + env "f" * t ^ 2) ^ q) * e1

theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real :=
  rubi1216r9Nondeg_holds Interp.real

theorem rule19_nondegenerate_complex : rule19_nondegenerate.Holds .complex :=
  rubi1216r9Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.6 #20 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule30_fractional_counterexample_real : ¬rule30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule30 h (by simp [rule30, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [rule30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule30, h0, h0.ne', pow_pos h0 2])
  real_defined [rule30] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.6 #14: rewriting as the same integral. -/
theorem rubi1216r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions
      rule24.body rule24.result
      rule24.integrals := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule24_fractional_real : rule24.HoldsF .real :=
  rubi1216r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule24_fractional_complex : rule24.HoldsF .complex :=
  rubi1216r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #15: rewriting as the same integral. -/
theorem rubi1216r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions
      rule25.body rule25.result
      rule25.integrals := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rubi1216r15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rubi1216r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #16: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi1216r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule26.conditions
      rule26.body rule26.result
      rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rubi1216r16_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real S1_2.section1StatedQuadratic_real_ord

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rubi1216r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex S1_2.section1StatedQuadratic_complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.6 #18: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi1216r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule28.conditions
      rule28.body rule28.result
      rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + (-1)) = P.pow (d + f * t ^ 2) q / (d + f * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + f * t ^ 2) (q + (-1)) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule28_fractional_real : rule28.HoldsF .real :=
  rubi1216r18_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real S1_2.section1StatedQuadratic_real_ord

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  rubi1216r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex S1_2.section1StatedQuadratic_complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.6 #19: raising `p` by 1. -/
theorem rubi1216r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule29.conditions
      rule29.body rule29.result
      rule29.integrals := by
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, hn3, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rule29_fractional_real : rule29.HoldsF .real :=
  rubi1216r19_holdsF Interp.real PowerExt.real PowerCalc.real S1_2.section1StatedQuadratic_real_ord

theorem rule29_fractional_complex : rule29.HoldsF .complex :=
  rubi1216r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2.section1StatedQuadratic_complex_ord

omit [CharZero 𝕜] in
/-- 1.2.1.6 #21: raising `p` by 1. -/
theorem rubi1216r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + 1) = P.pow (d + f * t ^ 2) q * (d + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + f * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : b ^ 2 * d * f + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rule31_fractional_real : rule31.HoldsF .real :=
  rubi1216r21_holdsF Interp.real PowerExt.real PowerCalc.real S1_2.section1StatedQuadratic_real_ord

theorem rule31_fractional_complex : rule31.HoldsF .complex :=
  rubi1216r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2.section1StatedQuadratic_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi1216r20` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rule30_nondegenerate : CRule :=
  { rule30 with
    id := rule30.id ++ "_nondegenerate"
    conditions := rule30.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.6 #20: raising `p` by 1. -/
theorem rubi1216r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
        rule30_nondegenerate.result
      rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, rule30, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2, -, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W2 at *
  generalize P.pow (a + c * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : e ^ 2 + -(4 * d * f) = w1 at *
  generalize hw2 : a * c * e ^ 2 + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real
  :=
  rubi1216r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2.section1StatedVariantProofsC_real_ord

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF
  .complex :=
  rubi1216r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2.section1StatedVariantProofsC_complex_ord

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #5: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi1216r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + e * x + f * x ^ 2) k)
      (h₃ : P.powDefined (a + b * x + c * x ^ 2) p) :=
    Toolkit.transfer K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.cubic (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi1216r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi1216r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #6: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi1216r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
      rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + e * x + f * x ^ 2) k)
      (h₃ : P.powDefined (a + c * x ^ 2) p) :=
    Toolkit.transfer K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.cubic (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi1216r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rubi1216r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #7: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi1216r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
      rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + f * x ^ 2) k)
      (h₃ : P.powDefined (a + b * x + c * x ^ 2) p) :=
    Toolkit.transfer K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.cubic (a := a) (b := b) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi1216r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rubi1216r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #8: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi1216r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
      rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + f * x ^ 2) k)
      (h₃ : P.powDefined (a + c * x ^ 2) p) :=
    Toolkit.transfer K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.cubic (a := a) (b := 0) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  rubi1216r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  rubi1216r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #10: for an integer `p`, the factor `x^p` joins the two quadratic powers. -/
theorem rubi1216r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body
      rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, ⟨k, hk⟩, he, hf⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined x k) (h₂ : P.powDefined (a + c * x ^ 2) k)
      (h₃ : P.powDefined (e * x + f * x ^ 2) q) :=
    Toolkit.transfer K (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rubi1216r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rubi1216r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #9: for an integer `p`, the factor `x^p` joins the two quadratic powers. -/
theorem rubi1216r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body
      rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h1, ⟨k, hk⟩, he, hf⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined x k) (h₂ : P.powDefined (a + b * x + c * x ^ 2) k)
      (h₃ : P.powDefined (e * x + f * x ^ 2) q) :=
    Toolkit.transfer K (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  rubi1216r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex :=
  rubi1216r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #17: raising the exponent of `a + c x^2` and lowering that of `d + e x + f x^2`. -/
theorem rubi1216r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions
      rule27_nondegenerate.body
      rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule27_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hDi := hD.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have dl : HasDerivAt (fun v => a * h + -(g * c * v)) (-(g * c)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (g * c)).neg.const_add (a * h)
  convert (((dl.mul (Toolkit.section1_2_1_5_hasDerivAt_even K hAi.self_of_nhds)).mul
    (Toolkit.section1_2_1_5_hasDerivAt_quadratic K hD.self_of_nhds)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (h1.const_mul (2 * (4 * a * c * (p + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hD0]
  generalize P.pow (a + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real :=
  rubi1216r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF .complex :=
  rubi1216r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #22: lowering the exponent of `a + b x + c x^2` and raising that of `d + e x + f x^2`. -/
theorem rubi1216r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions
      rule32_nondegenerate.body
      rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule32_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.section1_2_1_5_hasDerivAt_quadratic K hA.self_of_nhds).mul
    (Toolkit.section1_2_1_5_hasDerivAt_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul (-(2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + b * t + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + b * t + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  rubi1216r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
  rubi1216r22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #23: lowering the exponent of `a + c x^2` and raising that of `d + e x + f x^2`. -/
theorem rubi1216r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body
      rule33_nondegenerate.result rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.section1_2_1_5_hasDerivAt_even K hA.self_of_nhds).mul
    (Toolkit.section1_2_1_5_hasDerivAt_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul ((2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  rubi1216r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex :=
  rubi1216r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem int_two {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] :
    intValue? (2 : 𝕜) = some 2 := (intValue?_eq _ _).2 (by norm_num)

/-- Release #3 with its nondegeneracy condition: at `a = d = g = 1`, all other constants `0`, the
integrand is `1`, but the integral contains a power of `0`. -/
theorem rule3_nondegenerate_fractional_counterexample_real :
    ¬rule3_nondegenerate.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ rule3_nondegenerate.conditions,
      CondF Interp.real PowerExt.real env c := by
    simp [rule3_nondegenerate, rule3, CondF, DefinedF, evalF,
      PowerExt.real, Interp.real, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule3_nondegenerate.body := by
    simp [rule3_nondegenerate, rule3, DefinedF, evalF,
      PowerExt.real, Interp.real, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule3_nondegenerate, rule3, DefinedF, evalF,
      PowerExt.real, Interp.real, Function.update, env] at hI

/-- The same constants over `ℂ`. -/
theorem rule3_nondegenerate_fractional_counterexample_complex :
    ¬rule3_nondegenerate.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ rule3_nondegenerate.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [rule3_nondegenerate, rule3, CondF, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule3_nondegenerate.body := by
    simp [rule3_nondegenerate, rule3, DefinedF, evalF,
      PowerExt.complex, Interp.complex, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule3_nondegenerate, rule3, DefinedF, evalF,
      PowerExt.complex, Interp.complex, Function.update, env] at hI

/-- Release #4 with its nondegeneracy condition: at `a = d = g = 1`, all other constants `0`, the
integrand is `1`, but the integral contains a power of `0`. -/
theorem rule4_nondegenerate_fractional_counterexample_real :
    ¬rule4_nondegenerate.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ rule4_nondegenerate.conditions,
      CondF Interp.real PowerExt.real env c := by
    simp [rule4_nondegenerate, rule4, CondF, DefinedF, evalF,
      PowerExt.real, Interp.real, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule4_nondegenerate.body := by
    simp [rule4_nondegenerate, rule4, DefinedF, evalF,
      PowerExt.real, Interp.real, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule4_nondegenerate, rule4, DefinedF, evalF,
      PowerExt.real, Interp.real, Function.update, env] at hI

/-- The same constants over `ℂ`. -/
theorem rule4_nondegenerate_fractional_counterexample_complex :
    ¬rule4_nondegenerate.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ rule4_nondegenerate.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [rule4_nondegenerate, rule4, CondF, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule4_nondegenerate.body := by
    simp [rule4_nondegenerate, rule4, DefinedF, evalF,
      PowerExt.complex, Interp.complex, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule4_nondegenerate, rule4, DefinedF, evalF,
      PowerExt.complex, Interp.complex, Function.update, env] at hI

end

end OSR.Rubi.S1_2_1_5
