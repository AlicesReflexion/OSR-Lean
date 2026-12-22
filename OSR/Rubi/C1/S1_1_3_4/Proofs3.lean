module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_3_4.Lemmas
public import OSR.Rubi.C1.S1_1_3_4.Proofs1
public import OSR.Rubi.C1.S1_1_3_4.Proofs4
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule57_real : rule57.Holds .real := by
  apply S1.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rule57,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule57,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule57,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rule57,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rule57])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [rule57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [rule57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight,w0] at sourceW
    normalise [rule57,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight,w0]
    constructor
    · tauto
    · ring

end

section
open OSR OSR.Calculus

def rule55_nondegenerate : CRule := {rule55 with
  id := rule55.id ++ "_nondegenerate", conditions := rule55.conditions ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem r1134c55_failure   : ¬ AntiderivRecHolds Interp.real "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (rule55.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (rule55.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [rule55,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [rule55,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Real.sqrt_eq_zero'] at *
    (repeat' constructor) <;> positivity
  · intro j mem
    simp [rule55] at mem
    rcases mem with rfl|rfl
    · simpa [first,rule55] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,rule55] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [rule55,Defined,eval,Cond.Holds,sample,Interp.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Real.sqrt_eq_zero',recEnv]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule55_counterexample_real : ¬rule55.Holds .real := r1134c55_failure

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1134c55Nondeg_proof  (I : Interp K) (root_sq : ∀u, I.rootDefined u 2 → (I.root u 2)^2=u) : AntiderivRecHolds I "x" rule55_nondegenerate.conditions rule55_nondegenerate.body rule55_nondegenerate.result rule55_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "b") ≠ 0 := by
    have H := guards (rule55_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    simpa [rule55_nondegenerate,rule55,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rule55_nondegenerate,rule55,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule55_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule55_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((1:K)*((env "b")⁻¹)))).add (h2.const_mul (((-1):K)*((env "a")*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule55_nondegenerate,rule55,Defined,eval,im,i2,i4]
        obtain ⟨⟨he,_⟩,ha,hb⟩ := hs
        have sq := root_sq _ he
        generalize eA : I.root (env "a"+env "b"*t^4) 2 = A at ha sq ⊢
        generalize eB : I.root (env "c"+env "d"*t^4) 2 = B at hb ⊢
        field_simp [ha,hb,guard]
        linear_combination -sq

theorem rule55_nondegenerate_real : rule55_nondegenerate.Holds .real := r1134c55Nondeg_proof _ (fun _ hu => Real.sq_sqrt hu.2)

theorem rule55_nondegenerate_complex : rule55_nondegenerate.Holds .complex := r1134c55Nondeg_proof _ (fun u _ => by show OSR.FnC.sqrt u ^ 2 = u; exact Complex.cpow_ofNat_inv_pow u 2)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem r1134c70_proof [CharZero K] (I : Interp K) : AntiderivRecHolds I "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have det : env "b"*env "c" + -(env "a"*env "d")≠0 := by
    have tmp := guards (rule70.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule70,Cond.Holds,Defined,eval,im,i2,i3,i4] from tmp
  have branches : env "m"=env "n" ∨ env "m"=2*env "n" + -1 := by
    have tmp := guards (rule70.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule70,Cond.Holds,Defined,eval,im,i2,i3,i4] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rule70,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn] at hs
  have vn := (I.toInt?_eq _ _).1 hn
  have sm : I.toInt? (env "m"+ -env "n")=some (jm-jn) := (I.toInt?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  have cases : jm=jn ∨ jm=2*jn-1 := by
    rcases branches with h|h
    · left; exact_mod_cast (vm.symm.trans (h.trans vn))
    · right
      exact_mod_cast (show (jm:K)=2*(jn:K)-1 by rw [←vm,←vn,h];ring)
  constructor
  · intro j mem
    esimp [rule70,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at h ⊢
    all_goals
      have drop := (Lp46AlgebraKernels.split_power z jm jn (by grind) cases).1
      grind
  · intro Φ slopes
    have h1 := slopes (rule70.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule70.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm,recEnv,det]
    · have h := (h1.const_mul (((-1:K)*(env "a")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm] at hs
      convert h using 1
      · funext z
        esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm,recEnv]
      · esimp [rule70,Defined,eval,im,i2,i3,i4,hm,hn,sm]
        obtain ⟨_,_,ha,hb⟩ := hs
        rw [(Lp46AlgebraKernels.split_power t jm jn (by grind) cases).2]
        generalize eA : env "a"+env "b"*t^jn=A at ha ⊢
        generalize eB : env "c"+env "d"*t^jn=B at hb ⊢
        generalize eD : env "b"*env "c"+ -(env "a"*env "d")=Dval at det ⊢
        field_simp [ha,hb,det]
        subst A B Dval
        ring

theorem rule70_real : rule70.Holds .real := r1134c70_proof _

theorem rule70_complex : rule70.Holds .complex := r1134c70_proof _

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx16.rubi1134r49_counterexample_complex). -/
theorem rule54_counterexample_complex : ¬ rule54.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule54.conditions rule54.body rule54.result rule54.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (3 : ℂ) else if s = "d" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (3 : ℂ) else if s = "d" then (1 : ℂ) else 0) (1 : ℂ) rule54.body (by simp [rule54, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule54, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule54.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (3 : ℂ) else if s = "d" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule54, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule54, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule54, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pfPowerWeighted_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule71.conditions rule71.body
      rule71.result rule71.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.Statements.Helpers.detBC (.int 0)) (by simp [rule71])
  simp [Cond.Holds, Defined, eval] at hK
  rcases hm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule71, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule71, Defined, eval, hn] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule71, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule71, Defined, eval, Toolkit.toInt_neg_one, hm, hn] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rule71, Defined, eval, recEnv, Toolkit.toInt_neg_one, hK]
  · simp only [rule71, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule71, Defined, eval, Toolkit.toInt_neg_one, hm, hn] at ht
    have hA : ¬ env "a" + env "b" * t ^ n = 0 := by tauto
    have hB : ¬ env "c" + env "d" * t ^ n = 0 := by tauto
    have hfun : (fun w => eval I (recEnv env (rule71.integrals.map (·.1)) Φ "x" w)
        rule71.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule71, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule71, eval, Toolkit.toInt_neg_one, hm, hn]
    field_simp
    ring

theorem rule71_real : rule71.Holds .real := pfPowerWeighted_holds Interp.real

theorem rule71_complex : rule71.Holds .complex := pfPowerWeighted_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 3, d = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi1134r49_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule54_counterexample_real : ¬ rule54.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule54.conditions rule54.body rule54.result rule54.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (3 : ℝ) else if s = "d" then (1 : ℝ) else 0) (1 : ℝ) ?_ (Eventually.of_forall fun w => by simp [rule54, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)))
    (fun h w => w * (((rule54.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (3 : ℝ) else if s = "d" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule54, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule54, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule54, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.4 #64: rewriting as the same integral. -/
theorem rubi1134r64_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule72.conditions
      rule72.body rule72.result
      rule72.integrals := by
  intro env hcs t hF
  simp [rule72, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule72_fractional_real : rule72.HoldsF .real :=
  rubi1134r64_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule72_fractional_complex : rule72.HoldsF .complex :=
  rubi1134r64_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.3.4 #69: `x^m (a + b x^n)^p (c + d x^(-n))^q = x^(m - n q) (a + b x^n)^p (d + c x^n)^q`
for an integer `q`. -/
theorem rule79_fractional_real : rule79.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule79.conditions
    rule79.body rule79.result
      rule79.integrals
  intro env hcs t hF
  simp [rule79, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "q" = q, env "mn" = mn, env "m" = m at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff] at *
  obtain ⟨rfl, ⟨l, hl⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hl
  subst hl
  obtain ⟨⟨hM, hX, hA⟩, -, hC⟩ := hF
  have hP := hM.and (hX.and hC)
  have hY : ∀ᶠ x in 𝓝 t, d + c * x ^ n ≠ 0 := hP.mono fun x h => by
    have := Toolkit.base_ne_zero_of_powDefined h.2.2
    rw [Toolkit.flip_eq d c h.2.1] at this
    exact right_ne_zero_of_mul this
  rw [show m + -(n * l) = m + n * ((-l : ℤ) : ℝ) by push_cast; ring]
  refine ⟨⟨⟨hP.mono fun x h => def_add_mul (-l) h.1 h.2.1, hX, hA⟩, hX,
    hY.mono fun x h => Or.inr ⟨h, l, rfl⟩⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨hm0, h0, -⟩ := hP.self_of_nhds
  rw [pow_add_mul (-l) hm0 h0, Toolkit.flip_eq d c h0]
  simp only [Real.rpow_intCast]
  rw [mul_zpow, inv_zpow, zpow_neg]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor _root_.OSR.Toolkit.Statements.scaled
  _root_.OSR.Toolkit.Statements.binomialBody _root_.OSR.Toolkit.Statements.binomialInts _root_.OSR.Rubi.S1_1_3_4.rule11_nondegenerate
  _root_.OSR.Rubi.S1_1_3_4.rule22_nondegenerate _root_.OSR.Rubi.S1_1_3_4.rule23_nondegenerate
  _root_.OSR.Rubi.S1_1_3_4.listRule29_nondegenerate _root_.OSR.Rubi.S1_1_3_4.rubi1134r16Denominator
  _root_.OSR.Rubi.S1_1_3_4.rubi1134r16ExponentCondition _root_.OSR.Rubi.S1_1_3_4.rubi1134r27Denominator
  _root_.OSR.Rubi.S1_1_3_4.rubi1134r28Denominator _root_.OSR.Rubi.S1_1_3_4.rubi1134r29Denominator
  _root_.OSR.Rubi.S1_1_3_4.rule55
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem real_root (u : ℝ) (hu : Interp.real.rootDefined u 2) :
    Interp.real.root u 2 ^ 2 = u := Real.sq_sqrt hu.2

theorem complex_root (u : ℂ) (_ : Interp.complex.rootDefined u 2) :
    Interp.complex.root u 2 ^ 2 = u := Complex.cpow_ofNat_inv_pow _ 2

omit [CharZero 𝕜] in
/-- Release #57: the substitution `u = 1 / x`. -/
theorem r1134c57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule57.conditions rule57.body
      rule57.result rule57.integrals rule57.substs := by
  intro env hcs t hF
  simp [rule57, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, K.pow_int] at *
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have i1 := K.int_defined_nhds hi (-N)
  have i2 := K.int_defined_nhds hi (M + 2)
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i2, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem rule57_fractional_real : rule57.HoldsF .real :=
  r1134c57_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule57_fractional_complex : rule57.HoldsF .complex :=
  r1134c57_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #70: partial fractions in `x^n`. -/
theorem r1134c70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body
      rule70.result rule70.integrals := by
  intro env hcs t hF
  simp [rule70, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hr, hm⟩ := hcs
  obtain ⟨-, hN, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * P.pow x n ≠ 0 ∧ c + d * P.pow x n ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  have hp (x : 𝕜) (h : P.powDefined x n) :
      P.powDefined x (m + -n) ∧ P.pow x m = P.pow x (m + -n) * P.pow x n := by
    have hx := K.ne_zero _ _ h
    rcases hm with rfl | rfl
    · have h0 := K.int_defined x 0 hx
      have h1 := K.pow_int x 0
      rw [Int.cast_zero] at h0 h1
      rw [add_neg_cancel, h1, zpow_zero, one_mul]
      exact ⟨h0, rfl⟩
    · rw [show 2 * n + -1 + -n = n + -1 by ring, show 2 * n + -1 = n + n * ((1 : ℤ) : 𝕜) + -1 by
        push_cast; ring, K.pow_add_neg_one _ hx, K.pow_add_neg_one _ hx, (combine x n n 1 h h).2,
        zpow_one]
      exact ⟨K.defined_add_neg_one h, by ring⟩
  have hM := hN.mono fun x h => (hp x h).1
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hM, hN, hz.mono fun x h => Or.inl h.1⟩, hM, hN, hz.mono fun x h => Or.inl h.2⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(a * (b * c + -(a * d))⁻¹))).add (h2.const_mul (c * (b * c + -(a * d))⁻¹))
    using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [(hp t hN.self_of_nhds).2]
  generalize P.pow t (m + -n) = X
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rule70_fractional_real : rule70.HoldsF .real :=
  r1134c70_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule70_fractional_complex : rule70.HoldsF .complex :=
  r1134c70_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- Release #55: `x^4 = ((a + b x^4) - a) / b` next to two square roots. -/
theorem r1134c55Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u) :
    AntiderivRecHoldsF I P "x" rule55_nondegenerate.conditions rule55_nondegenerate.body
      rule55_nondegenerate.result rule55_nondegenerate.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rule55_nondegenerate])
  simp [CondF, DefinedF, evalF] at hb
  simp [rule55_nondegenerate, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, I.root (a + b * x ^ 4) 2 ≠ 0 ∧ I.root (c + d * x ^ 4) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hR0, hQ0⟩ := hz.self_of_nhds
  have hR2 := root _ hR.self_of_nhds
  refine ⟨⟨⟨hR, hQ, hz.mono fun x h => Or.inl h.2⟩, ⟨hR, hQ⟩, hD⟩, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul b⁻¹).add (h2.const_mul (-(a * b⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (a + b * t ^ 4) 2 = R at *
  generalize I.root (c + d * t ^ 4) 2 = Q at *
  field_simp
  linear_combination -hR2

theorem rule55_nondegenerate_fractional_real : rule55_nondegenerate.HoldsF .real :=
  r1134c55Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_root

theorem rule55_nondegenerate_fractional_complex : rule55_nondegenerate.HoldsF .complex :=
  r1134c55Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root

end

end OSR.Rubi.S1_1_3_4
