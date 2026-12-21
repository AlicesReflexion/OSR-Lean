module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp48AlgebraKernels
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Proofs1
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_3.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.IntegrationRec297
public import OSR.Toolkit.IntegrationRec298
public import OSR.Toolkit.Lp40AlgebraFolds
public import OSR.Toolkit.Lp50AlgebraProofs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_1_3
public import OSR.Toolkit.Statements.ConstantFactor
public import OSR.Toolkit.Statements.IntegrationRecovered
public import OSR.Toolkit.Statements.LinearParts
public import OSR.Toolkit.Statements.MixedTransfer
public import OSR.Toolkit.Syntax.Lp50AlgebraWitnesses

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem twoFactors_holds (C : Calc I) : rule4_constant.HoldsIn I := by
  exact Toolkit.extract C S1_2_1_2.rule1_constant.conditions Toolkit.Statements.twoPowers Toolkit.Statements.quadratic Toolkit.Statements.constantFactor_scalar (by decide)
    (by simp [Toolkit.Statements.twoPowers, Toolkit.Statements.onePower, Toolkit.Statements.linearParts_affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) Toolkit.constantQuadratic

theorem rule4_constant_real : rule4_constant.Holds .real :=
  twoFactors_holds Calc.real

theorem rule4_constant_complex : rule4_constant.Holds .complex :=
  twoFactors_holds Calc.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1213c8_proof (I : Interp K) : AntiderivRecHolds I "x"
    rule8.conditions rule8.body rule8.result rule8.integrals := by
  apply Toolkit.lp40AlgebraFolds_residual
  intro env guards t source
  have E0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [rule8])).2.2
    simpa [eval] using H
  have E1 : ((env "e"*env "f")+(env "d"*env "g"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int (0))) (by simp [rule8])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule8,Defined,eval,E0,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule8,Defined,eval,E0,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "d"*env "f")+(env "e"*env "g"*(z^2)))=(env "d"+(env "e"*z))*(env "f"+(env "g"*z)) := by
    linear_combination -z*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rule8,Defined,eval,E0,hn,hp,i2,i3,i4] at hz
    normalise [rule8,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rule8,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_zpow]

theorem rule8_real : rule8.Holds .real := r1213c8_proof Interp.real

theorem rule8_complex : rule8.Holds .complex := r1213c8_proof Interp.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1213c9_proof  (I : Interp K) : AntiderivRecHolds I "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  constructor
  · intro j mem
    simplifyExpr [rule9,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule9,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule9.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule9.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule9,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule9,Defined,eval,im,i2,i4,recEnv]
    · have h := (h1.const_mul ((env "b"))).add (h2.const_mul ((1:K)))
      have hs := source.self_of_nhds
      simplifyExpr [rule9,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule9,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule9,Defined,eval,im,i2,i4]
        ring

theorem rule9_real : rule9.Holds .real := r1213c9_proof _

theorem rule9_complex : rule9.Holds .complex := r1213c9_proof _

end

section
open OSR OSR.Calculus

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

theorem r1213c4Nondeg_weighted [CharZero K] (I : Interp K) :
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
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hn] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hn,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rule4_nondegenerate,rule4,weightedEnv,Defined,eval,im,i2,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient,hm,hn,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := square_power (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1213c4Nondeg_weighted _)

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient) (by decide) (r1213c4Nondeg_weighted _)

theorem r1213c2_weighted  :
    WeightedStep Interp.real rule2.conditions rule2.body rule2.integrals[0].2 _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule2.conditions[0] (by exact List.getElem_mem ..)
  project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,Cond.Holds] at rel
  have ratioPos := gs rule2.conditions[1] (by exact List.getElem_mem ..)
  project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,Cond.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm,hn,hp] at source
  have vm := (intValue?_eq _ _).1 hm
  have vj := (intValue?_eq _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq _ _).2 (by rw [vm,vj];push_cast;ring)
  project [rule2,weightedEnv,Defined,eval,im,i2,Interp.real,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := left_ne_zero_of_mul (ne_of_gt ratioPos.2)
  have fac := proportional (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := sumlaw (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rule2_real : rule2.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio) (by decide) (r1213c2_weighted)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1213c4_failure [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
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
theorem rule4_counterexample_real : ¬rule4.Holds .real := r1213c4_failure _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule4_counterexample_complex : ¬rule4.Holds .complex := r1213c4_failure _

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with d = 2, m = -1 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but a residual integrand is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR3.r28_counterexample_real). -/
theorem rule3_counterexample_real : ¬ rule3.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule3.conditions rule3.body rule3.result rule3.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "d" then (2 : ℝ) else if s = "m" then (-1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule3, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

/-- counterexample: with a = 2 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but a residual integrand is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR3.r29_counterexample_real). -/
theorem rule10_counterexample_real : ¬ rule10.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule10.conditions rule10.body rule10.result rule10.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule10, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule10, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule10, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule10, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp60Cx3.r28_counterexample_complex). -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule3.conditions rule3.body rule3.result rule3.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "d" then (2 : ℂ) else if s = "m" then (-1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "d" then (2 : ℂ) else if s = "m" then (-1 : ℂ) else 0) (1 : ℂ) rule3.body (by simp [rule3, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_2.lp60Cx3_cx_sqrt_eq_zero, S1_2.lp60Cx3_cx_sqrt_one, S1_2.lp60Cx3_cx_sqrt_2, S1_2.lp60Cx3_cx_sqrt_inv_2, S1_2.lp60Cx3_cx_sqrt_3, S1_2.lp60Cx3_cx_sqrt_inv_3, S1_2.lp60Cx3_cx_sqrt_4, S1_2.lp60Cx3_cx_sqrt_inv_4, S1_2.lp60Cx3_cx_sqrt_5, S1_2.lp60Cx3_cx_sqrt_inv_5, S1_2.lp60Cx3_cx_sqrt_6, S1_2.lp60Cx3_cx_sqrt_inv_6, S1_2.lp60Cx3_cx_sqrt_7, S1_2.lp60Cx3_cx_sqrt_inv_7, S1_2.lp60Cx3_cx_sqrt_8, S1_2.lp60Cx3_cx_sqrt_inv_8, S1_2.lp60Cx3_cx_sqrt_9, S1_2.lp60Cx3_cx_sqrt_inv_9, S1_2.lp60Cx3_cx_sqrt_10, S1_2.lp60Cx3_cx_sqrt_inv_10, S1_2.lp60Cx3_cx_sqrt_11, S1_2.lp60Cx3_cx_sqrt_inv_11, S1_2.lp60Cx3_cx_sqrt_12, S1_2.lp60Cx3_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_2.lp60Cx3_cx_sqrt_eq_zero, S1_2.lp60Cx3_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_2.lp60Cx3_cx_sqrt_2, S1_2.lp60Cx3_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_2.lp60Cx3_cx_sqrt_3, S1_2.lp60Cx3_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_2.lp60Cx3_cx_sqrt_4, S1_2.lp60Cx3_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_2.lp60Cx3_cx_sqrt_5, S1_2.lp60Cx3_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_2.lp60Cx3_cx_sqrt_6, S1_2.lp60Cx3_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_2.lp60Cx3_cx_sqrt_7, S1_2.lp60Cx3_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_2.lp60Cx3_cx_sqrt_8, S1_2.lp60Cx3_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_2.lp60Cx3_cx_sqrt_9, S1_2.lp60Cx3_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_2.lp60Cx3_cx_sqrt_10, S1_2.lp60Cx3_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_2.lp60Cx3_cx_sqrt_11, S1_2.lp60Cx3_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_2.lp60Cx3_cx_sqrt_12, S1_2.lp60Cx3_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule3, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_2.lp60Cx3_cx_sqrt_eq_zero, S1_2.lp60Cx3_cx_sqrt_one, S1_2.lp60Cx3_cx_sqrt_2, S1_2.lp60Cx3_cx_sqrt_inv_2, S1_2.lp60Cx3_cx_sqrt_3, S1_2.lp60Cx3_cx_sqrt_inv_3, S1_2.lp60Cx3_cx_sqrt_4, S1_2.lp60Cx3_cx_sqrt_inv_4, S1_2.lp60Cx3_cx_sqrt_5, S1_2.lp60Cx3_cx_sqrt_inv_5, S1_2.lp60Cx3_cx_sqrt_6, S1_2.lp60Cx3_cx_sqrt_inv_6, S1_2.lp60Cx3_cx_sqrt_7, S1_2.lp60Cx3_cx_sqrt_inv_7, S1_2.lp60Cx3_cx_sqrt_8, S1_2.lp60Cx3_cx_sqrt_inv_8, S1_2.lp60Cx3_cx_sqrt_9, S1_2.lp60Cx3_cx_sqrt_inv_9, S1_2.lp60Cx3_cx_sqrt_10, S1_2.lp60Cx3_cx_sqrt_inv_10, S1_2.lp60Cx3_cx_sqrt_11, S1_2.lp60Cx3_cx_sqrt_inv_11, S1_2.lp60Cx3_cx_sqrt_12, S1_2.lp60Cx3_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_2.lp60Cx3_cx_sqrt_eq_zero, S1_2.lp60Cx3_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_2.lp60Cx3_cx_sqrt_2, S1_2.lp60Cx3_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_2.lp60Cx3_cx_sqrt_3, S1_2.lp60Cx3_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_2.lp60Cx3_cx_sqrt_4, S1_2.lp60Cx3_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_2.lp60Cx3_cx_sqrt_5, S1_2.lp60Cx3_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_2.lp60Cx3_cx_sqrt_6, S1_2.lp60Cx3_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_2.lp60Cx3_cx_sqrt_7, S1_2.lp60Cx3_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_2.lp60Cx3_cx_sqrt_8, S1_2.lp60Cx3_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_2.lp60Cx3_cx_sqrt_9, S1_2.lp60Cx3_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_2.lp60Cx3_cx_sqrt_10, S1_2.lp60Cx3_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_2.lp60Cx3_cx_sqrt_11, S1_2.lp60Cx3_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_2.lp60Cx3_cx_sqrt_12, S1_2.lp60Cx3_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule3, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_2.lp60Cx3_cx_sqrt_eq_zero, S1_2.lp60Cx3_cx_sqrt_one, S1_2.lp60Cx3_cx_sqrt_2, S1_2.lp60Cx3_cx_sqrt_inv_2, S1_2.lp60Cx3_cx_sqrt_3, S1_2.lp60Cx3_cx_sqrt_inv_3, S1_2.lp60Cx3_cx_sqrt_4, S1_2.lp60Cx3_cx_sqrt_inv_4, S1_2.lp60Cx3_cx_sqrt_5, S1_2.lp60Cx3_cx_sqrt_inv_5, S1_2.lp60Cx3_cx_sqrt_6, S1_2.lp60Cx3_cx_sqrt_inv_6, S1_2.lp60Cx3_cx_sqrt_7, S1_2.lp60Cx3_cx_sqrt_inv_7, S1_2.lp60Cx3_cx_sqrt_8, S1_2.lp60Cx3_cx_sqrt_inv_8, S1_2.lp60Cx3_cx_sqrt_9, S1_2.lp60Cx3_cx_sqrt_inv_9, S1_2.lp60Cx3_cx_sqrt_10, S1_2.lp60Cx3_cx_sqrt_inv_10, S1_2.lp60Cx3_cx_sqrt_11, S1_2.lp60Cx3_cx_sqrt_inv_11, S1_2.lp60Cx3_cx_sqrt_12, S1_2.lp60Cx3_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_2.lp60Cx3_cx_sqrt_eq_zero, S1_2.lp60Cx3_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_2.lp60Cx3_cx_sqrt_2, S1_2.lp60Cx3_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_2.lp60Cx3_cx_sqrt_3, S1_2.lp60Cx3_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_2.lp60Cx3_cx_sqrt_4, S1_2.lp60Cx3_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_2.lp60Cx3_cx_sqrt_5, S1_2.lp60Cx3_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_2.lp60Cx3_cx_sqrt_6, S1_2.lp60Cx3_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_2.lp60Cx3_cx_sqrt_7, S1_2.lp60Cx3_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_2.lp60Cx3_cx_sqrt_8, S1_2.lp60Cx3_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_2.lp60Cx3_cx_sqrt_9, S1_2.lp60Cx3_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_2.lp60Cx3_cx_sqrt_10, S1_2.lp60Cx3_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_2.lp60Cx3_cx_sqrt_11, S1_2.lp60Cx3_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_2.lp60Cx3_cx_sqrt_12, S1_2.lp60Cx3_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [rule3, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1_2.lp60Cx3_cx_sqrt_eq_zero, S1_2.lp60Cx3_cx_sqrt_one, S1_2.lp60Cx3_cx_sqrt_2, S1_2.lp60Cx3_cx_sqrt_inv_2, S1_2.lp60Cx3_cx_sqrt_3, S1_2.lp60Cx3_cx_sqrt_inv_3, S1_2.lp60Cx3_cx_sqrt_4, S1_2.lp60Cx3_cx_sqrt_inv_4, S1_2.lp60Cx3_cx_sqrt_5, S1_2.lp60Cx3_cx_sqrt_inv_5, S1_2.lp60Cx3_cx_sqrt_6, S1_2.lp60Cx3_cx_sqrt_inv_6, S1_2.lp60Cx3_cx_sqrt_7, S1_2.lp60Cx3_cx_sqrt_inv_7, S1_2.lp60Cx3_cx_sqrt_8, S1_2.lp60Cx3_cx_sqrt_inv_8, S1_2.lp60Cx3_cx_sqrt_9, S1_2.lp60Cx3_cx_sqrt_inv_9, S1_2.lp60Cx3_cx_sqrt_10, S1_2.lp60Cx3_cx_sqrt_inv_10, S1_2.lp60Cx3_cx_sqrt_11, S1_2.lp60Cx3_cx_sqrt_inv_11, S1_2.lp60Cx3_cx_sqrt_12, S1_2.lp60Cx3_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1_2.lp60Cx3_cx_sqrt_eq_zero, S1_2.lp60Cx3_cx_sqrt_one, cx_sin_one, cx_cos_one, S1_2.lp60Cx3_cx_sqrt_2, S1_2.lp60Cx3_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1_2.lp60Cx3_cx_sqrt_3, S1_2.lp60Cx3_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1_2.lp60Cx3_cx_sqrt_4, S1_2.lp60Cx3_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1_2.lp60Cx3_cx_sqrt_5, S1_2.lp60Cx3_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1_2.lp60Cx3_cx_sqrt_6, S1_2.lp60Cx3_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1_2.lp60Cx3_cx_sqrt_7, S1_2.lp60Cx3_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1_2.lp60Cx3_cx_sqrt_8, S1_2.lp60Cx3_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1_2.lp60Cx3_cx_sqrt_9, S1_2.lp60Cx3_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1_2.lp60Cx3_cx_sqrt_10, S1_2.lp60Cx3_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1_2.lp60Cx3_cx_sqrt_11, S1_2.lp60Cx3_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1_2.lp60Cx3_cx_sqrt_12, S1_2.lp60Cx3_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rule5_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_3_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)]
  priority := 3440
  description := "RUBI 1.2.1.3 #5"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#5"

def rule6_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_3_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 2))) (.int 0)]
  priority := 3460
  description := "RUBI 1.2.1.3 #7"
  provenance := _root_.OSR.IntegrationNum1.Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, e = 1, f = 1, g = 1, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1213r5_counterexample_real and rubi1213r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule5.conditions rule5.body rule5.result
  refine not_antiderivHoldsUnder (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [rule5, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [rule5, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4]) ?_
  intro h
  simp [rule5, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at a = 1, e = 1, f = 1, g = 1, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1213r5_counterexample_real and rubi1213r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_counterexample_complex : ¬ rule5.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule5.conditions rule5.body rule5.result
  refine not_antiderivHoldsUnder (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [rule5, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [rule5, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4]) ?_
  intro h
  simp [rule5, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at c = -1, d = -1, f = -1, g = -1, m = -1, p = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1213r7_counterexample_real and rubi1213r7_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule6_counterexample_real : ¬ rule6.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule6.conditions rule6.body rule6.result rule6.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "d" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "p" then -1 else 0) (1 : ℝ) (by simp [rule6, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule6, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (fun h w => w * (((rule6.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" ∨ s = "d" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "p" then -1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule6, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at c = -1, d = -1, f = -1, g = -1, m = -1, p = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1213r7_counterexample_real and rubi1213r7_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule6_counterexample_complex : ¬ rule6.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule6.conditions rule6.body rule6.result rule6.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "d" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "p" then -1 else 0) (1 : ℂ) (by simp [rule6, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule6, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (fun h w => w * (((rule6.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" ∨ s = "d" ∨ s = "f" ∨ s = "g" ∨ s = "m" ∨ s = "p" then -1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule6, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec297_iv2R] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hr2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rule5_nondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "e" * env "f") + (((-1) * env "d") * env "g") ≠ 0 := by
    have h := hc3
    simp [Cond.Holds, Defined, eval] at h
    intro h0; apply h.2; linear_combination h0
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "c") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.integrationRec297_iv2R] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec297_iv2R] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec297_iv2R] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule5_nondegenerate, Defined, eval, Interp.real, emm1, emk1, Toolkit.integrationRec297_ivm1R,
        Toolkit.integrationRec297_iv2R] at h hn3_0 hn3_1 hn3_2 hda hdc ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule5_nondegenerate.result) =
            fun w => ((((((-1) * env "f") * env "g") * ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "b" * (env "p" + 1)) *
            ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹) := by
      funext w
      simp [rule5_nondegenerate, eval, Interp.real, emm1, emk1, Toolkit.integrationRec297_ivm1R, Toolkit.integrationRec297_iv2R, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule5_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule5_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.integrationRec297_iv2R]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((((-1) * env "f") *
        env "g"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "b" * (env "p" + 1)) * ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℝ) + (2 * ((k : ℤ) : ℝ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn3_1c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (0) * hr0 +
            (-env "a"*env "e"*env "f"*env "g"/3 + env "b"*env "d"*env "g"^2*t/3 -
            env "b"*env "e"*env "f"^2/3 - env "b"*env "e"*env "f"*env "g"*t -
            2*env "c"*env "d"*env "f"*env "g"*t/3 - env "c"*env "e"*env "f"*env "g"*t^2) * hr1c +
            (0) * hr2
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "e"*env "f"^2*Pk/2 +
            env "b"*env "d"*env "f"*env "g"*Pk*t*((k : ℤ) : ℝ)/2 +
            3*env "b"*env "d"*env "f"*env "g"*Pk*t/4 + env "b"*env "e"*env "f"^2*Pk*t/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2*((k : ℤ) : ℝ)/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2) * hr0 +
            (env "a"*env "b"^2*env "d"*env "g"^2*Pk*t/2 -
            env "a"*env "b"^2*env "e"*env "f"^2*Pk/2 -
            env "a"*env "b"^2*env "e"*env "f"*env "g"*Pk*t -
            env "b"^3*env "d"*env "f"*env "g"*Pk*t/4 + env "b"^3*env "d"*env "g"^2*Pk*t^2/2 -
            env "b"^3*env "e"*env "f"^2*Pk*t/2 - 5*env "b"^3*env "e"*env "f"*env "g"*Pk*t^2/4 -
            env "b"^2*env "c"*env "d"*env "f"*env "g"*Pk*t^2 +
            env "b"^2*env "c"*env "d"*env "g"^2*Pk*t^3/2 -
            env "b"^2*env "c"*env "e"*env "f"^2*Pk*t^2/2 -
            2*env "b"^2*env "c"*env "e"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "d"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "e"*env "f"*env "g"*Pk*t^4) * hr1c +
            (env "a"^2*env "e"*env "f"*Pk + env "a"*env "b"*env "d"*env "g"*Pk*t/2 +
            env "a"*env "b"*env "e"*env "f"*Pk*t + env "b"^2*env "d"*env "g"*Pk*t^2/2 +
            env "b"^2*env "e"*env "f"*Pk*t^2/4 + env "b"*env "c"*env "d"*env "g"*Pk*t^3/2) * hr2
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (-env "d"*env "e"*env "f"^2*Pm - env "e"^2*env "f"^2*Pm*t) * hr0 +
            (-env "a"*env "b"*env "d"*env "e"*env "f"*env "g"*Pm -
            env "a"*env "b"*env "e"^2*env "f"*env "g"*Pm*t -
            env "b"^2*env "d"*env "e"*env "f"*env "g"*Pm*t -
            env "b"^2*env "e"^2*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "d"*env "e"*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "e"^2*env "f"*env "g"*Pm*t^3) * hr1c +
            (-2*env "a"*env "d"*env "e"*env "f"*Pm - 2*env "a"*env "e"^2*env "f"*Pm*t -
            env "b"*env "d"^2*env "g"*Pm*t - env "b"*env "d"*env "e"*env "g"*Pm*t^2) * hr2
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "e" * env "f" + -(env "d" * env "g") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        field_simp
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "d"*env "e"*env "f"^2*Pk*Pm*((m : ℤ) : ℝ)/2 +
            env "a"*env "d"*env "e"*env "f"^2*Pk*Pm/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((k : ℤ) : ℝ)/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/4 +
            3*env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℝ) +
            3*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/4 +
            7*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/4 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((k : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "g"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"^2*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t +
            env "a"*env "b"^2*env "d"*env "e"*env "g"^2*Pk*Pm*t^2/2 -
            env "a"*env "b"^2*env "e"^2*env "f"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^2 -
            env "b"^3*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"^3*env "d"^2*env "g"^2*Pk*Pm*t^2/2 -
            env "b"^3*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 -
            3*env "b"^3*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/2 +
            env "b"^3*env "d"*env "e"*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^3*env "e"^2*env "f"^2*Pk*Pm*t^2/2 -
            5*env "b"^3*env "e"^2*env "f"*env "g"*Pk*Pm*t^3/4 -
            env "b"^2*env "c"*env "d"^2*env "f"*env "g"*Pk*Pm*t^2 +
            env "b"^2*env "c"*env "d"^2*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^2*env "c"*env "d"*env "e"*env "f"^2*Pk*Pm*t^2/2 -
            3*env "b"^2*env "c"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^3 +
            env "b"^2*env "c"*env "d"*env "e"*env "g"^2*Pk*Pm*t^4/2 -
            env "b"^2*env "c"*env "e"^2*env "f"^2*Pk*Pm*t^3/2 -
            2*env "b"^2*env "c"*env "e"^2*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "d"^2*env "f"*env "g"*Pk*Pm*t^3 -
            2*env "b"*env "c"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^5) * hr1c +
            (env "a"^2*env "d"*env "e"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "a"^2*env "d"*env "e"*env "f"*Pk*Pm +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2/2 +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ) +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2/2 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ)/4 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2/4 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3/2 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3*((m : ℤ) : ℝ)/4 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3/4 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4*((m : ℤ) : ℝ)/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4/2) * hr2

set_option maxHeartbeats 1000000 in
theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec297_iv2C] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hr2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rule5_nondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "e" * env "f") + (((-1) * env "d") * env "g") ≠ 0 := by
    have h := hc3
    simp [Cond.Holds, Defined, eval] at h
    intro h0; apply h.2; linear_combination h0
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "c") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.integrationRec297_iv2C] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec297_iv2C] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule5_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec297_iv2C] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, emm1, emk1, Toolkit.integrationRec297_ivm1C,
        Toolkit.integrationRec297_iv2C] at h hn3_0 hn3_1 hn3_2 hda hdc ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule5_nondegenerate.result) =
            fun w => ((((((-1) * env "f") * env "g") * ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "b" * (env "p" + 1)) *
            ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹) := by
      funext w
      simp [rule5_nondegenerate, eval, Interp.complex, emm1, emk1, Toolkit.integrationRec297_ivm1C, Toolkit.integrationRec297_iv2C, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule5_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule5_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec297_iv2C]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((((-1) * env "f") *
        env "g"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "b" * (env "p" + 1)) * ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℂ) + (2 * ((k : ℤ) : ℂ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn3_1c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (0) * hr0 +
            (-env "a"*env "e"*env "f"*env "g"/3 + env "b"*env "d"*env "g"^2*t/3 -
            env "b"*env "e"*env "f"^2/3 - env "b"*env "e"*env "f"*env "g"*t -
            2*env "c"*env "d"*env "f"*env "g"*t/3 - env "c"*env "e"*env "f"*env "g"*t^2) * hr1c +
            (0) * hr2
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "e"*env "f"^2*Pk/2 +
            env "b"*env "d"*env "f"*env "g"*Pk*t*((k : ℤ) : ℂ)/2 +
            3*env "b"*env "d"*env "f"*env "g"*Pk*t/4 + env "b"*env "e"*env "f"^2*Pk*t/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2*((k : ℤ) : ℂ)/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2) * hr0 +
            (env "a"*env "b"^2*env "d"*env "g"^2*Pk*t/2 -
            env "a"*env "b"^2*env "e"*env "f"^2*Pk/2 -
            env "a"*env "b"^2*env "e"*env "f"*env "g"*Pk*t -
            env "b"^3*env "d"*env "f"*env "g"*Pk*t/4 + env "b"^3*env "d"*env "g"^2*Pk*t^2/2 -
            env "b"^3*env "e"*env "f"^2*Pk*t/2 - 5*env "b"^3*env "e"*env "f"*env "g"*Pk*t^2/4 -
            env "b"^2*env "c"*env "d"*env "f"*env "g"*Pk*t^2 +
            env "b"^2*env "c"*env "d"*env "g"^2*Pk*t^3/2 -
            env "b"^2*env "c"*env "e"*env "f"^2*Pk*t^2/2 -
            2*env "b"^2*env "c"*env "e"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "d"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "e"*env "f"*env "g"*Pk*t^4) * hr1c +
            (env "a"^2*env "e"*env "f"*Pk + env "a"*env "b"*env "d"*env "g"*Pk*t/2 +
            env "a"*env "b"*env "e"*env "f"*Pk*t + env "b"^2*env "d"*env "g"*Pk*t^2/2 +
            env "b"^2*env "e"*env "f"*Pk*t^2/4 + env "b"*env "c"*env "d"*env "g"*Pk*t^3/2) * hr2
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (-env "d"*env "e"*env "f"^2*Pm - env "e"^2*env "f"^2*Pm*t) * hr0 +
            (-env "a"*env "b"*env "d"*env "e"*env "f"*env "g"*Pm -
            env "a"*env "b"*env "e"^2*env "f"*env "g"*Pm*t -
            env "b"^2*env "d"*env "e"*env "f"*env "g"*Pm*t -
            env "b"^2*env "e"^2*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "d"*env "e"*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "e"^2*env "f"*env "g"*Pm*t^3) * hr1c +
            (-2*env "a"*env "d"*env "e"*env "f"*Pm - 2*env "a"*env "e"^2*env "f"*Pm*t -
            env "b"*env "d"^2*env "g"*Pm*t - env "b"*env "d"*env "e"*env "g"*Pm*t^2) * hr2
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec297_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "e" * env "f" + -(env "d" * env "g") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        field_simp
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "d"*env "e"*env "f"^2*Pk*Pm*((m : ℤ) : ℂ)/2 +
            env "a"*env "d"*env "e"*env "f"^2*Pk*Pm/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((k : ℤ) : ℂ)/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/4 +
            3*env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℂ) +
            3*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/4 +
            7*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/4 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((k : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "g"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"^2*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t +
            env "a"*env "b"^2*env "d"*env "e"*env "g"^2*Pk*Pm*t^2/2 -
            env "a"*env "b"^2*env "e"^2*env "f"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^2 -
            env "b"^3*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"^3*env "d"^2*env "g"^2*Pk*Pm*t^2/2 -
            env "b"^3*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 -
            3*env "b"^3*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/2 +
            env "b"^3*env "d"*env "e"*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^3*env "e"^2*env "f"^2*Pk*Pm*t^2/2 -
            5*env "b"^3*env "e"^2*env "f"*env "g"*Pk*Pm*t^3/4 -
            env "b"^2*env "c"*env "d"^2*env "f"*env "g"*Pk*Pm*t^2 +
            env "b"^2*env "c"*env "d"^2*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^2*env "c"*env "d"*env "e"*env "f"^2*Pk*Pm*t^2/2 -
            3*env "b"^2*env "c"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^3 +
            env "b"^2*env "c"*env "d"*env "e"*env "g"^2*Pk*Pm*t^4/2 -
            env "b"^2*env "c"*env "e"^2*env "f"^2*Pk*Pm*t^3/2 -
            2*env "b"^2*env "c"*env "e"^2*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "d"^2*env "f"*env "g"*Pk*Pm*t^3 -
            2*env "b"*env "c"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^5) * hr1c +
            (env "a"^2*env "d"*env "e"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "a"^2*env "d"*env "e"*env "f"*Pk*Pm +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2/2 +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ) +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2/2 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ)/4 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2/4 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3/2 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3*((m : ℤ) : ℂ)/4 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3/4 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4*((m : ℤ) : ℂ)/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4/2) * hr2

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec298_iv2R] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hn2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.integrationRec298_iv2R] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn2v : ((2 * env "c") * env "f") + (-env "b" * env "g") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.integrationRec298_iv2R] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3 : ((2 * env "c") * env "d") + (((-1) * env "b") * env "e") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.integrationRec298_iv2R] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3v : ((2 * env "c") * env "d") + (-env "b" * env "e") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.integrationRec298_iv2R] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 2))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn4_0 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec298_iv2R, h0] at hc4
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn2 (by linear_combination (2*env "f") * hzc + (-env "g") * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.integrationRec298_iv2R] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec298_iv2R] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.integrationRec298_iv2R] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emm1, Toolkit.integrationRec298_iv2R] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule6_nondegenerate, Defined, eval, recEnv, Interp.real, emm1, emk1, Toolkit.integrationRec298_ivm1R,
        Toolkit.integrationRec298_iv2R] at h hn2 hn3 hn4_0 hdc ⊢
    try tauto
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 1) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emm1, Toolkit.integrationRec298_iv2R, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule6_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule6_nondegenerate.result) =
            fun w => ((((((-2) * env "c") * ((env "e" * env "f") + (((-1) * env "d") * env "g"))) *
            ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "p" + 1) *
            ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e"))) ^ 2))⁻¹) +
            ((((2 * env "c") * env "f") + (((-1) * env "b") * env "g")) *
            ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule6_nondegenerate, eval, recEnv, Interp.real, emm1, emk1, Toolkit.integrationRec298_ivm1R, Toolkit.integrationRec298_iv2R,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule6_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule6_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.integrationRec298_iv2R]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((((-2) * env "c") *
        ((env "e" * env "f") +
        (((-1) * env "d") * env "g"))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "p" + 1) * ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e"))) ^ 2))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℝ) + (2 * ((k : ℤ) : ℝ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn4_0c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn4_0
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "d"*env "e"*env "g"/2 + env "e"^2*env "f"/2) * hr0 +
            (env "b"^2*env "d"*env "e"*env "g"/2 - env "b"^2*env "e"^2*env "f"/2 +
            2*env "b"*env "c"*env "d"*env "e"*env "g"*t - 2*env "b"*env "c"*env "e"^2*env "f"*t +
            2*env "c"^2*env "d"*env "e"*env "g"*t^2 - 2*env "c"^2*env "e"^2*env "f"*t^2) * hr1c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "d"*env "e"*env "g"*Pk/2 +
            env "a"*env "e"^2*env "f"*Pk/2 - env "b"*env "d"*env "e"*env "g"*Pk*t*((k : ℤ) : ℝ) -
            2*env "b"*env "d"*env "e"*env "g"*Pk*t + env "b"*env "e"^2*env "f"*Pk*t*((k : ℤ) : ℝ) +
            2*env "b"*env "e"^2*env "f"*Pk*t -
            env "c"*env "d"*env "e"*env "g"*Pk*t^2*((k : ℤ) : ℝ) -
            2*env "c"*env "d"*env "e"*env "g"*Pk*t^2 +
            env "c"*env "e"^2*env "f"*Pk*t^2*((k : ℤ) : ℝ) + 2*env "c"*env "e"^2*env "f"*Pk*t^2) *
            hr0 + (env "a"*env "b"^2*env "d"*env "e"*env "g"*Pk/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*Pk/2 + env "b"^3*env "d"*env "e"*env "g"*Pk*t -
            env "b"^3*env "e"^2*env "f"*Pk*t + 3*env "b"^2*env "c"*env "d"*env "e"*env "g"*Pk*t^2 -
            3*env "b"^2*env "c"*env "e"^2*env "f"*Pk*t^2 +
            4*env "b"*env "c"^2*env "d"*env "e"*env "g"*Pk*t^3 -
            4*env "b"*env "c"^2*env "e"^2*env "f"*Pk*t^3 +
            2*env "c"^3*env "d"*env "e"*env "g"*Pk*t^4 - 2*env "c"^3*env "e"^2*env "f"*Pk*t^4) *
            hr1c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "d"^2*env "e"*env "g"*Pm*((m : ℤ) : ℝ)/2 -
            env "d"^2*env "e"*env "g"*Pm/2 + env "d"*env "e"^2*env "f"*Pm*((m : ℤ) : ℝ)/2 +
            env "d"*env "e"^2*env "f"*Pm/2 - env "d"*env "e"^2*env "g"*Pm*t*((m : ℤ) : ℝ)/2 -
            env "d"*env "e"^2*env "g"*Pm*t/2 + env "e"^3*env "f"*Pm*t*((m : ℤ) : ℝ)/2 +
            env "e"^3*env "f"*Pm*t/2) * hr0 +
            (env "b"^2*env "d"^2*env "e"*env "g"*Pm/2 - env "b"^2*env "d"*env "e"^2*env "f"*Pm/2 +
            env "b"^2*env "d"*env "e"^2*env "g"*Pm*t/2 - env "b"^2*env "e"^3*env "f"*Pm*t/2 +
            2*env "b"*env "c"*env "d"^2*env "e"*env "g"*Pm*t -
            2*env "b"*env "c"*env "d"*env "e"^2*env "f"*Pm*t +
            2*env "b"*env "c"*env "d"*env "e"^2*env "g"*Pm*t^2 -
            2*env "b"*env "c"*env "e"^3*env "f"*Pm*t^2 +
            2*env "c"^2*env "d"^2*env "e"*env "g"*Pm*t^2 -
            2*env "c"^2*env "d"*env "e"^2*env "f"*Pm*t^2 +
            2*env "c"^2*env "d"*env "e"^2*env "g"*Pm*t^3 - 2*env "c"^2*env "e"^3*env "f"*Pm*t^3) *
            hr1c
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "d" * 2 * env "c" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "d"^2*env "e"*env "g"*Pk*Pm*((m : ℤ) : ℝ)/2 -
            env "a"*env "d"^2*env "e"*env "g"*Pk*Pm/2 +
            env "a"*env "d"*env "e"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ)/2 +
            env "a"*env "d"*env "e"^2*env "f"*Pk*Pm/2 -
            env "a"*env "d"*env "e"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/2 -
            env "a"*env "d"*env "e"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "e"^3*env "f"*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "e"^3*env "f"*Pk*Pm*t/2 -
            env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t*((k : ℤ) : ℝ) -
            env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t*((m : ℤ) : ℝ) -
            2*env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t +
            env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t*((k : ℤ) : ℝ) +
            env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            2*env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t -
            env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2*((k : ℤ) : ℝ) -
            env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ) -
            2*env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2 +
            env "b"*env "e"^3*env "f"*Pk*Pm*t^2*((k : ℤ) : ℝ) +
            env "b"*env "e"^3*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ) +
            2*env "b"*env "e"^3*env "f"*Pk*Pm*t^2 -
            env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℝ) -
            env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ) -
            2*env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2 +
            env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2*((k : ℤ) : ℝ) +
            env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ) +
            2*env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2 -
            env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3*((k : ℤ) : ℝ) -
            env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ) -
            2*env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3 +
            env "c"*env "e"^3*env "f"*Pk*Pm*t^3*((k : ℤ) : ℝ) +
            env "c"*env "e"^3*env "f"*Pk*Pm*t^3*((m : ℤ) : ℝ) +
            2*env "c"*env "e"^3*env "f"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "e"*env "g"*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"^2*env "f"*Pk*Pm/2 +
            env "a"*env "b"^2*env "d"*env "e"^2*env "g"*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^3*env "f"*Pk*Pm*t/2 +
            env "b"^3*env "d"^2*env "e"*env "g"*Pk*Pm*t -
            env "b"^3*env "d"*env "e"^2*env "f"*Pk*Pm*t +
            env "b"^3*env "d"*env "e"^2*env "g"*Pk*Pm*t^2 - env "b"^3*env "e"^3*env "f"*Pk*Pm*t^2 +
            3*env "b"^2*env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2 -
            3*env "b"^2*env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2 +
            3*env "b"^2*env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3 -
            3*env "b"^2*env "c"*env "e"^3*env "f"*Pk*Pm*t^3 +
            4*env "b"*env "c"^2*env "d"^2*env "e"*env "g"*Pk*Pm*t^3 -
            4*env "b"*env "c"^2*env "d"*env "e"^2*env "f"*Pk*Pm*t^3 +
            4*env "b"*env "c"^2*env "d"*env "e"^2*env "g"*Pk*Pm*t^4 -
            4*env "b"*env "c"^2*env "e"^3*env "f"*Pk*Pm*t^4 +
            2*env "c"^3*env "d"^2*env "e"*env "g"*Pk*Pm*t^4 -
            2*env "c"^3*env "d"*env "e"^2*env "f"*Pk*Pm*t^4 +
            2*env "c"^3*env "d"*env "e"^2*env "g"*Pk*Pm*t^5 -
            2*env "c"^3*env "e"^3*env "f"*Pk*Pm*t^5) * hr1c

set_option maxHeartbeats 1000000 in
theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec298_iv2C] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hn2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.integrationRec298_iv2C] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn2v : ((2 * env "c") * env "f") + (-env "b" * env "g") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.integrationRec298_iv2C] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3 : ((2 * env "c") * env "d") + (((-1) * env "b") * env "e") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.integrationRec298_iv2C] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn3v : ((2 * env "c") * env "d") + (-env "b" * env "e") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.integrationRec298_iv2C] using hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule6_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 2))) (.int 0)) (by simp [rule6_nondegenerate])
  have hn4_0 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec298_iv2C, h0] at hc4
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn2 (by linear_combination (2*env "f") * hzc + (-env "g") * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.integrationRec298_iv2C] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec298_iv2C] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec298_iv2C] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emm1, Toolkit.integrationRec298_iv2C] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule6_nondegenerate, Defined, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.integrationRec298_ivm1C,
        Toolkit.integrationRec298_iv2C] at h hn2 hn3 hn4_0 hdc ⊢
    try tauto
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 1) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emm1, Toolkit.integrationRec298_iv2C, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule6_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule6_nondegenerate.result) =
            fun w => ((((((-2) * env "c") * ((env "e" * env "f") + (((-1) * env "d") * env "g"))) *
            ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "p" + 1) *
            ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e"))) ^ 2))⁻¹) +
            ((((2 * env "c") * env "f") + (((-1) * env "b") * env "g")) *
            ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule6_nondegenerate, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.integrationRec298_ivm1C, Toolkit.integrationRec298_iv2C,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule6_nondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rule6_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.integrationRec298_iv2C]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((((-2) * env "c") *
        ((env "e" * env "f") +
        (((-1) * env "d") * env "g"))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "p" + 1) * ((((2 * env "c") * env "d") + (((-1) * env "b") * env "e"))) ^ 2))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℂ) + (2 * ((k : ℤ) : ℂ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn4_0c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn4_0
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "d"*env "e"*env "g"/2 + env "e"^2*env "f"/2) * hr0 +
            (env "b"^2*env "d"*env "e"*env "g"/2 - env "b"^2*env "e"^2*env "f"/2 +
            2*env "b"*env "c"*env "d"*env "e"*env "g"*t - 2*env "b"*env "c"*env "e"^2*env "f"*t +
            2*env "c"^2*env "d"*env "e"*env "g"*t^2 - 2*env "c"^2*env "e"^2*env "f"*t^2) * hr1c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "d"*env "e"*env "g"*Pk/2 +
            env "a"*env "e"^2*env "f"*Pk/2 - env "b"*env "d"*env "e"*env "g"*Pk*t*((k : ℤ) : ℂ) -
            2*env "b"*env "d"*env "e"*env "g"*Pk*t + env "b"*env "e"^2*env "f"*Pk*t*((k : ℤ) : ℂ) +
            2*env "b"*env "e"^2*env "f"*Pk*t -
            env "c"*env "d"*env "e"*env "g"*Pk*t^2*((k : ℤ) : ℂ) -
            2*env "c"*env "d"*env "e"*env "g"*Pk*t^2 +
            env "c"*env "e"^2*env "f"*Pk*t^2*((k : ℤ) : ℂ) + 2*env "c"*env "e"^2*env "f"*Pk*t^2) *
            hr0 + (env "a"*env "b"^2*env "d"*env "e"*env "g"*Pk/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*Pk/2 + env "b"^3*env "d"*env "e"*env "g"*Pk*t -
            env "b"^3*env "e"^2*env "f"*Pk*t + 3*env "b"^2*env "c"*env "d"*env "e"*env "g"*Pk*t^2 -
            3*env "b"^2*env "c"*env "e"^2*env "f"*Pk*t^2 +
            4*env "b"*env "c"^2*env "d"*env "e"*env "g"*Pk*t^3 -
            4*env "b"*env "c"^2*env "e"^2*env "f"*Pk*t^3 +
            2*env "c"^3*env "d"*env "e"*env "g"*Pk*t^4 - 2*env "c"^3*env "e"^2*env "f"*Pk*t^4) *
            hr1c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        have hdn0 : 2 * env "c" * env "d" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "d"^2*env "e"*env "g"*Pm*((m : ℤ) : ℂ)/2 -
            env "d"^2*env "e"*env "g"*Pm/2 + env "d"*env "e"^2*env "f"*Pm*((m : ℤ) : ℂ)/2 +
            env "d"*env "e"^2*env "f"*Pm/2 - env "d"*env "e"^2*env "g"*Pm*t*((m : ℤ) : ℂ)/2 -
            env "d"*env "e"^2*env "g"*Pm*t/2 + env "e"^3*env "f"*Pm*t*((m : ℤ) : ℂ)/2 +
            env "e"^3*env "f"*Pm*t/2) * hr0 +
            (env "b"^2*env "d"^2*env "e"*env "g"*Pm/2 - env "b"^2*env "d"*env "e"^2*env "f"*Pm/2 +
            env "b"^2*env "d"*env "e"^2*env "g"*Pm*t/2 - env "b"^2*env "e"^3*env "f"*Pm*t/2 +
            2*env "b"*env "c"*env "d"^2*env "e"*env "g"*Pm*t -
            2*env "b"*env "c"*env "d"*env "e"^2*env "f"*Pm*t +
            2*env "b"*env "c"*env "d"*env "e"^2*env "g"*Pm*t^2 -
            2*env "b"*env "c"*env "e"^3*env "f"*Pm*t^2 +
            2*env "c"^2*env "d"^2*env "e"*env "g"*Pm*t^2 -
            2*env "c"^2*env "d"*env "e"^2*env "f"*Pm*t^2 +
            2*env "c"^2*env "d"*env "e"^2*env "g"*Pm*t^3 - 2*env "c"^2*env "e"^3*env "f"*Pm*t^3) *
            hr1c
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.integrationRec298_zsplit ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.integrationRec298_zsplit (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "d" * 2 * env "c" + -(env "e" * env "b") ≠ 0 :=
            fun h0 => hn3 (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "d"^2*env "e"*env "g"*Pk*Pm*((m : ℤ) : ℂ)/2 -
            env "a"*env "d"^2*env "e"*env "g"*Pk*Pm/2 +
            env "a"*env "d"*env "e"^2*env "f"*Pk*Pm*((m : ℤ) : ℂ)/2 +
            env "a"*env "d"*env "e"^2*env "f"*Pk*Pm/2 -
            env "a"*env "d"*env "e"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/2 -
            env "a"*env "d"*env "e"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "e"^3*env "f"*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "e"^3*env "f"*Pk*Pm*t/2 -
            env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t*((k : ℤ) : ℂ) -
            env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t*((m : ℤ) : ℂ) -
            2*env "b"*env "d"^2*env "e"*env "g"*Pk*Pm*t +
            env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t*((k : ℤ) : ℂ) +
            env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            2*env "b"*env "d"*env "e"^2*env "f"*Pk*Pm*t -
            env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2*((k : ℤ) : ℂ) -
            env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ) -
            2*env "b"*env "d"*env "e"^2*env "g"*Pk*Pm*t^2 +
            env "b"*env "e"^3*env "f"*Pk*Pm*t^2*((k : ℤ) : ℂ) +
            env "b"*env "e"^3*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ) +
            2*env "b"*env "e"^3*env "f"*Pk*Pm*t^2 -
            env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℂ) -
            env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ) -
            2*env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2 +
            env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2*((k : ℤ) : ℂ) +
            env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ) +
            2*env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2 -
            env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3*((k : ℤ) : ℂ) -
            env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ) -
            2*env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3 +
            env "c"*env "e"^3*env "f"*Pk*Pm*t^3*((k : ℤ) : ℂ) +
            env "c"*env "e"^3*env "f"*Pk*Pm*t^3*((m : ℤ) : ℂ) +
            2*env "c"*env "e"^3*env "f"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "e"*env "g"*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"^2*env "f"*Pk*Pm/2 +
            env "a"*env "b"^2*env "d"*env "e"^2*env "g"*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^3*env "f"*Pk*Pm*t/2 +
            env "b"^3*env "d"^2*env "e"*env "g"*Pk*Pm*t -
            env "b"^3*env "d"*env "e"^2*env "f"*Pk*Pm*t +
            env "b"^3*env "d"*env "e"^2*env "g"*Pk*Pm*t^2 - env "b"^3*env "e"^3*env "f"*Pk*Pm*t^2 +
            3*env "b"^2*env "c"*env "d"^2*env "e"*env "g"*Pk*Pm*t^2 -
            3*env "b"^2*env "c"*env "d"*env "e"^2*env "f"*Pk*Pm*t^2 +
            3*env "b"^2*env "c"*env "d"*env "e"^2*env "g"*Pk*Pm*t^3 -
            3*env "b"^2*env "c"*env "e"^3*env "f"*Pk*Pm*t^3 +
            4*env "b"*env "c"^2*env "d"^2*env "e"*env "g"*Pk*Pm*t^3 -
            4*env "b"*env "c"^2*env "d"*env "e"^2*env "f"*Pk*Pm*t^3 +
            4*env "b"*env "c"^2*env "d"*env "e"^2*env "g"*Pk*Pm*t^4 -
            4*env "b"*env "c"^2*env "e"^3*env "f"*Pk*Pm*t^4 +
            2*env "c"^3*env "d"^2*env "e"*env "g"*Pk*Pm*t^4 -
            2*env "c"^3*env "d"*env "e"^2*env "f"*Pk*Pm*t^4 +
            2*env "c"^3*env "d"*env "e"^2*env "g"*Pk*Pm*t^5 -
            2*env "c"^3*env "e"^3*env "f"*Pk*Pm*t^5) * hr1c

end

section
open Calculus

/-- RUBI 1.2.1.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 5 (OSR legacy ID). -/
def rule5_source : CRule := { rule5 with
  id := "integration.source_1_2_1_3_r5"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:5"
  priority := 101288
  description := "RUBI 1.2.1.3, source rule 5 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:5"
    "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#5" "61e9c18ea248061cd83c67882f7c91a73cef912d" }

/-- counterexample: at a = 1, e = 1, f = 1, g = 1, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1213r5_counterexample_real and rubi1213r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_source_counterexample_real : ¬ rule5_source.Holds .real :=
  rule5_counterexample_real

/-- counterexample: at a = 1, e = 1, f = 1, g = 1, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1213r5_counterexample_real and rubi1213r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_source_counterexample_complex : ¬ rule5_source.Holds .complex :=
  rule5_counterexample_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Distribute the quadratic across the residuals without changing either exponent. -/
theorem r1213c9_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result
      rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, evalF, recEnv] at hF ⊢
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (env "b")).add h2 using 1
  ring

theorem rule9_fractional_real : rule9.HoldsF .real :=
  r1213c9_holdsF Interp.real PowerExt.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  r1213c9_holdsF Interp.complex PowerExt.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem twoFactors_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule4_constant.conditions rule4_constant.body rule4_constant.result
      rule4_constant.integrals := by
  intro env hcs t hF
  simp [rule4_constant, Toolkit.Statements.twoPowers, Toolkit.Statements.onePower, Toolkit.Statements.constantFactor_scalar, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, DefinedF, evalF,
    CondF, recEnv, K.pow_two] at hcs hF ⊢
  obtain ⟨hb, -, hc⟩ := hcs
  simp [hc] at hb hF ⊢
  simp [hb] at hF ⊢
  refine ⟨hF.1, fun Φ h1 => ⟨hF.2, ?_⟩⟩
  simpa only [mul_comm (P.pow (env "a") (env "p"))] using
    h1.const_mul (P.pow (env "a") (env "p"))

theorem rule4_constant_fractional_real : rule4_constant.HoldsF .real :=
  twoFactors_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_constant_fractional_complex : rule4_constant.HoldsF .complex :=
  twoFactors_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rubi1213r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
      rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hq, hm, hf, hn⟩ := hcs
  obtain ⟨hL, hQ⟩ := hF
  let D := b * (p + 1) * (e * f + -(d * g))
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hn.1.1 hn.1.2) hn.2
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl hn⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2)
    (K.defined_add_one hQ.self_of_nhds) (Toolkit.quadratic_deriv a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (-(f * g))).mul h2).mul_const D⁻¹ using 1
  · funext v
    simp only [Pi.mul_apply]
    ring
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  have hm' : m + 1 = -2 * (p + 1) := by linear_combination hm
  rw [hm']
  have hc : c ≠ 0 := by
    intro h
    have hb2 : b ^ 2 = 0 := by simpa [h] using hq
    exact (pow_ne_zero 2 hn.1.1) hb2
  have hbf : b * f - 2 * a * g = 0 := by
    apply (mul_eq_zero.mp (show 2 * c * (b * f - 2 * a * g) = 0 by
      linear_combination g * hq + b * hf)).resolve_left (mul_ne_zero two_ne_zero hc)
  linear_combination X * Y * (p + 1) *
    (-(e * f) * hbf + -(d * g * t) * hf)

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi1213r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi1213r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rubi1213r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
      rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hq, hm, -, hh, hp, -⟩ := hcs
  obtain ⟨hL, hQ⟩ := hF
  have hL' := hL.mono fun _ h => K.defined_add_one h
  have hQ' := hQ.mono fun _ h => K.defined_add_one h
  refine ⟨⟨hL', hQ⟩, fun Φ h1 => ⟨⟨⟨⟨hL', hQ'⟩, Or.inl ⟨hp, hh⟩⟩, Or.inl hh⟩, ?_⟩⟩
  let H := 2 * c * d + -(b * e)
  let J := 2 * c * f + -(b * g)
  let R := e * f + -(d * g)
  let D := (p + 1) * H ^ 2
  have hD : D ≠ 0 := mul_ne_zero hp (pow_ne_zero _ hh)
  have h2 := K.hasDerivAt_comp (f := fun v => d + e * v) hL'.self_of_nhds
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h3 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2)
    hQ'.self_of_nhds (Toolkit.quadratic_deriv a b c t)
  simp only [K.pow_neg_one]
  change HasDerivAt (fun v => -(2 * c * R * P.pow (d + e * v) (m + 1) *
    P.pow (a + b * v + c * v ^ 2) (p + 1) * D⁻¹) + J * H⁻¹ * Φ "I1" v) _ t
  convert ((((h2.const_mul (-(2 * c * R))).mul h3).mul_const D⁻¹).add
    (h1.const_mul (J * H⁻¹))) using 1
  · funext v
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  simp only [add_sub_cancel_right, mul_one, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  have hm' : m + 1 = -2 * (p + 1) := by linear_combination hm
  have hshift : 2 * c * ((b + 2 * c * t) * (d + e * t) - 2 * e * (a + b * t + c * t ^ 2)) =
      H * (b + 2 * c * t) := by
    dsimp [H]
    linear_combination e * hq
  rw [hm']
  have hInv : (p + 1) * D⁻¹ * H = H⁻¹ := by
    dsimp [D]
    field_simp [hp, hh]
  calc
    _ = X * Y * H⁻¹ * (J * (d + e * t) - R * (b + 2 * c * t)) := by
      have hi := mul_inv_cancel₀ (show H ≠ 0 from hh)
      apply (mul_left_cancel₀ (show H ≠ 0 from hh))
      have h₁ : J * (d + e * t) - R * (b + 2 * c * t) = H * (f + g * t) := by
        dsimp [J, R, H]
        ring
      rw [h₁]
      linear_combination -X * Y * (f + g * t) * H * hi
    _ = _ := by
      linear_combination X * Y * R * (p + 1) * D⁻¹ * hshift + X * Y * R * (b + 2 * c * t) * hInv

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi1213r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi1213r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
theorem r1213c8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body
      rule8.result rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hrel, hd, hf⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have factor (z : 𝕜) : d * f + e * g * z ^ 2 = (d + e * z) * (f + g * z) := by
    linear_combination -z * hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) m) :
      P.powDefined (d * f + e * g * z ^ 2) m ∧
      P.pow (d * f + e * g * z ^ 2) m = P.pow (d + e * z) m * P.pow (f + g * z) m := by
    rw [factor]
    by_cases hi : ∃ j : ℤ, m = j
    · obtain ⟨j, rfl⟩ := hi
      have h₁₀ := K.ne_zero _ _ h₁
      have h₂₀ := K.ne_zero _ _ h₂
      have h₀ := mul_ne_zero h₁₀ h₂₀
      exact ⟨K.int_defined _ j h₀, by rw [K.pow_int _ j, K.pow_int _ j, K.pow_int _ j, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? m = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact combine d e f g m z (hd.resolve_left hi') (hf.resolve_left hi') hrel hi h₁ h₂
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).1
  rwa [(step t hL.self_of_nhds hM.self_of_nhds).2] at h

theorem rule8_fractional_real : rule8.HoldsF .real :=
  r1213c8_holdsF Interp.real PowerExt.real PowerCalc.real S1_2.real_conjugate

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  r1213c8_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2.complex_conjugate

theorem complex_add_powers (u m n : ℂ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n) ∧
    PowerExt.complex.pow u (m + n) = PowerExt.complex.pow u m * PowerExt.complex.pow u n := by
  refine ⟨?_, Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, j, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, k, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, j + k, by push_cast; rfl⟩

omit [CharZero 𝕜] in
theorem r1213c2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (scale : ∀ r u m : 𝕜, I.lt 0 r → P.powDefined (r * u) m →
      r ≠ 0 ∧ P.powDefined r m ∧ P.powDefined u m ∧ P.pow (r * u) m = P.pow r m * P.pow u m)
    (combine : ∀ u m n : 𝕜, P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n) ∧ P.pow u (m + n) = P.pow u m * P.pow u n) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, hg, hr⟩ := hcs
  have hg0 := K.ne_of_closed_neg_one hg
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  let r := e * g⁻¹
  have factor (z : 𝕜) : d + e * z = r * (f + g * z) := by
    dsimp [r]
    field_simp
    linear_combination -hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) n) :
      P.powDefined r m ∧ P.powDefined (f + g * z) (m + n) ∧
      P.pow (d + e * z) m * P.pow (f + g * z) n = P.pow r m * P.pow (f + g * z) (m + n) := by
    rw [factor] at h₁ ⊢
    obtain ⟨-, hR, hM', hpow⟩ := scale r (f + g * z) m hr h₁
    obtain ⟨hh, hsum⟩ := combine (f + g * z) m n hM' h₂
    exact ⟨hR, hh, by rw [hpow, hsum, mul_assoc]⟩
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  obtain ⟨hR, -, heq⟩ := step t hL.self_of_nhds hM.self_of_nhds
  refine ⟨⟨hg, hR⟩, ?_⟩
  rw [heq, mul_assoc]
  exact h.const_mul (P.pow r m)

theorem rule2_fractional_real : rule2.HoldsF .real := by
  apply r1213c2_holdsF Interp.real PowerExt.real PowerCalc.real _ real_add_powers
  intro r u m hr hm
  change 0 < r at hr
  refine ⟨hr.ne', Or.inl hr, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have hu := pos_of_mul_pos_right h hr.le
    exact ⟨Or.inl hu, Real.mul_rpow hr.le hu.le⟩
  · exact ⟨Or.inr ⟨right_ne_zero_of_mul h, j, rfl⟩,
      by simp [PowerExt.real, Real.rpow_intCast, mul_zpow]⟩

theorem rule2_fractional_complex : rule2.HoldsF .complex := by
  apply r1213c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex _ complex_add_powers
  intro r u m hr hm
  change (0 : ℂ).im = 0 ∧ r.im = 0 ∧ (0 : ℂ).re < r.re at hr
  obtain ⟨-, hi, hp⟩ := hr
  have hr' : r = (r.re : ℂ) := Complex.ext rfl (by simpa using hi)
  have hs : r ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have h0 := PowerCalc.complex.ne_zero _ _ hm
  have hu := right_ne_zero_of_mul h0
  refine ⟨left_ne_zero_of_mul h0, Or.inl hs, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have harg : (r * u).arg = u.arg := by rw [hr', Complex.arg_real_mul _ hp]
    have hu' : u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
      ⟨harg ▸ Complex.slitPlane_arg_ne_pi h, hu⟩
    refine ⟨Or.inl hu', Complex.mul_cpow ?_ _⟩
    rw [show r.arg = 0 from Complex.arg_eq_zero_iff.mpr ⟨hp.le, hi⟩, zero_add]
    exact u.arg_mem_Ioc
  · exact ⟨Or.inr ⟨hu, j, rfl⟩, by simp [PowerExt.complex, Complex.cpow_intCast, mul_zpow]⟩

omit [CharZero 𝕜] in
theorem rubi1213r91_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body
      rule15.result rule15.integrals := by
  intro env _ t hF
  simp [rule15, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi1213r91_holdsF Interp.real PowerExt.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi1213r91_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r96_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body
      rule20.result rule20.integrals := by
  intro env _ t hF
  simp [rule20, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rubi1213r96_holdsF Interp.real PowerExt.real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rubi1213r96_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r101_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body
      rule25.result rule25.integrals := by
  intro env _ t hF
  simp [rule25, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rubi1213r101_holdsF Interp.real PowerExt.real

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rubi1213r101_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1213r91_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule15.conditions rule15.body
      rule15.result rule15.integrals := by
  intro env _ t hF
  simp [rule15, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rule15_real : rule15.Holds .real :=
  rubi1213r91_holds Interp.real

theorem rule15_complex : rule15.Holds .complex :=
  rubi1213r91_holds Interp.complex

omit [CharZero 𝕜] in
theorem rubi1213r96_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule20.conditions rule20.body
      rule20.result rule20.integrals := by
  intro env _ t hF
  simp [rule20, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rule20_real : rule20.Holds .real :=
  rubi1213r96_holds Interp.real

theorem rule20_complex : rule20.Holds .complex :=
  rubi1213r96_holds Interp.complex

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule17_counterexample_real : ¬ rule17.Holds .real := by
  apply not_antiderivSubstHolds_integrand (Toolkit.constantTrinomial 0 0) 0
  · simp [rule17]
  · have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
    have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
    exact Eventually.of_forall fun _ => by
      norm_num [rule17, Defined, eval, Interp.real, Toolkit.constantTrinomial, i2, im]
  · have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
    have i4 : intValue? (4:ℝ) = some 4 := (intValue?_eq _ _).2 (by norm_num)
    have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
    simp [rule17, Defined, eval, Interp.real, Toolkit.constantTrinomial, im, i2, i4]

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule17_counterexample_complex : ¬ rule17.Holds .complex := by
  apply not_antiderivSubstHolds_integrand (Toolkit.constantTrinomial 0 0) 0
  · simp [rule17]
  · have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
    have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
    exact Eventually.of_forall fun _ => by
      norm_num [rule17, Defined, eval, Interp.complex, Toolkit.constantTrinomial, i2, im, FnC.sqrt,
        Complex.mem_slitPlane_iff]
  · have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
    have i4 : intValue? (4:ℂ) = some 4 := (intValue?_eq _ _).2 (by norm_num)
    have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
    simp [rule17, Defined, eval, Interp.complex, Toolkit.constantTrinomial, im, i2, i4]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

theorem r1213c2_complex_step :
    WeightedStep Interp.complex rule2.conditions rule2.body rule2.integrals[0].2 _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio := by
  intro env gs z w source
  have im : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule2.conditions[0] (by exact List.getElem_mem ..)
  simp [rule2, Defined, eval, Interp.complex, Cond.Holds] at rel
  have ratioPos := gs rule2.conditions[1] (by exact List.getElem_mem ..)
  simp [rule2, Defined, eval, im, Interp.complex, Cond.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · simp [rule2, weightedEnv, Defined, eval, i2, Interp.complex, hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · simp [rule2, weightedEnv, Defined, eval, i2, Interp.complex, hm, hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · simp [rule2, weightedEnv, Defined, eval, i2, Interp.complex, hm, hn, hp] at source
  have vm := (intValue?_eq _ _).1 hm
  have vj := (intValue?_eq _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq _ _).2 (by rw [vm,vj];push_cast;ring)
  simp [rule2,weightedEnv,Defined,eval,im,i2,Interp.complex,_root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := by
    intro h
    simp [h] at ratioPos
  have fac := proportional (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := sumlaw (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rule2_complex : rule2.Holds .complex :=
  scaled (C := _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio) (by decide) r1213c2_complex_step

end

end OSR.Rubi.S1_2_1_3
