module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.FractionalPower.TrinomialToolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec105
public import OSR.Toolkit.IntegrationRec30
public import OSR.Toolkit.Lp53RefS1
public import OSR.Toolkit.Lp62Cx16
public import OSR.Toolkit.Lp62Cx8
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule75_real : rule75.Holds .real := by
  apply S1.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rule75,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule75,Defined,eval,Interp.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rule75,Defined,eval,Interp.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule75,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rule75,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rule75])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule75])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq _ _).2 (by rw [val];push_cast;ring)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [rule75,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [rule75,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0] at sourceW
    normalise [rule75,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0]
    constructor
    · tauto
    · ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with a = 1, d = 1, m = 1, n = 1, n2 = 2, p = -2 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefS1.r101_counterexample_real). -/
theorem rule72_counterexample_real : ¬ rule72.Holds .real := by
  show ¬ Toolkit.r101.Holds .real
  show ¬ AntiderivRecHolds Interp.real "x" Toolkit.r101.conditions Toolkit.r101.body Toolkit.r101.result Toolkit.r101.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℝ) else if s = "d" then (1 : ℝ) else if s = "m" then (1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (-2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [Toolkit.r101, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [Toolkit.r101, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((Toolkit.r101.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (1 : ℝ) else if s = "d" then (1 : ℝ) else if s = "m" then (1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (-2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [Toolkit.r101, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [Toolkit.r101, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [Toolkit.r101, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx16.rubi1234r65_counterexample_complex). -/
theorem rule69_counterexample_complex : ¬ rule69.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule69.conditions rule69.body rule69.result rule69.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (-3 : ℂ) else if s = "d" then (2 : ℂ) else if s = "f" then (2 : ℂ) else if s = "m" then (2 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (-3 : ℂ) else if s = "d" then (2 : ℂ) else if s = "f" then (2 : ℂ) else if s = "m" then (2 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-2 : ℂ) else 0) (1 : ℂ) rule69.body (by simp [rule69, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule69, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule69.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then (-3 : ℂ) else if s = "d" then (2 : ℂ) else if s = "f" then (2 : ℂ) else if s = "m" then (2 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule69, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule69, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule69, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx16.rubi1234r68_counterexample_complex). -/
theorem rule72_listRule68_counterexample_complex : ¬ rule72_listRule68.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule72_listRule68.conditions rule72_listRule68.body rule72_listRule68.result rule72_listRule68.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (-3 : ℂ) else if s = "d" then (3 : ℂ) else if s = "f" then (4 : ℂ) else if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (-3 : ℂ) else if s = "d" then (3 : ℂ) else if s = "f" then (4 : ℂ) else if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-3 : ℂ) else 0) (1 : ℂ) rule72_listRule68.body (by simp [rule72_listRule68, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule72_listRule68, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule72_listRule68.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (-3 : ℂ) else if s = "d" then (3 : ℂ) else if s = "f" then (4 : ℂ) else if s = "m" then (3 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-3 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule72_listRule68, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule72_listRule68, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule72_listRule68, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx16.rubi1234r62_counterexample_complex). -/
theorem rule66_counterexample_complex : ¬ rule66.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule66.conditions rule66.body rule66.result rule66.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (-2 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "f" then (1 : ℂ) else if s = "m" then (-2 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (-2 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "f" then (1 : ℂ) else if s = "m" then (-2 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) rule66.body (by simp [rule66, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule66, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule66.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (-2 : ℂ) else if s = "e" then ((1 : ℂ) / 2) else if s = "f" then (1 : ℂ) else if s = "m" then (-2 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule66, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule66, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule66, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx16.rubi1234r63_counterexample_complex). -/
theorem rule67_counterexample_complex : ¬ rule67.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule67.conditions rule67.body rule67.result rule67.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then ((1 : ℂ) / 2) else if s = "c" then ((-1 : ℂ) / 2) else if s = "e" then ((1 : ℂ) / 2) else if s = "f" then (2 : ℂ) else if s = "m" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then ((1 : ℂ) / 2) else if s = "c" then ((-1 : ℂ) / 2) else if s = "e" then ((1 : ℂ) / 2) else if s = "f" then (2 : ℂ) else if s = "m" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) rule67.body (by simp [rule67, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule67, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule67.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then ((1 : ℂ) / 2) else if s = "c" then ((-1 : ℂ) / 2) else if s = "e" then ((1 : ℂ) / 2) else if s = "f" then (2 : ℂ) else if s = "m" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule67, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule67, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule67, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx16_cx_sqrt_eq_zero, Toolkit.lp62Cx16_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx16_cx_sqrt_2, Toolkit.lp62Cx16_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx16_cx_sqrt_3, Toolkit.lp62Cx16_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx16_cx_sqrt_4, Toolkit.lp62Cx16_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx16_cx_sqrt_5, Toolkit.lp62Cx16_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx16_cx_sqrt_6, Toolkit.lp62Cx16_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx16_cx_sqrt_7, Toolkit.lp62Cx16_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx16_cx_sqrt_8, Toolkit.lp62Cx16_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx16_cx_sqrt_9, Toolkit.lp62Cx16_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx16_cx_sqrt_10, Toolkit.lp62Cx16_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx16_cx_sqrt_11, Toolkit.lp62Cx16_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx16_cx_sqrt_12, Toolkit.lp62Cx16_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx8.r101_counterexample_complex). -/
theorem rule72_counterexample_complex : ¬ rule72.Holds .complex := by
  show ¬ Toolkit.r101.Holds .complex
  show ¬ AntiderivRecHolds Interp.complex "x" Toolkit.r101.conditions Toolkit.r101.body Toolkit.r101.result Toolkit.r101.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (1 : ℂ) else if s = "m" then (1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (1 : ℂ) else if s = "m" then (1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-2 : ℂ) else 0) (1 : ℂ) Toolkit.r101.body (by simp [Toolkit.r101, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx8_cx_sqrt_eq_zero, Toolkit.lp62Cx8_cx_sqrt_one, Toolkit.lp62Cx8_cx_sqrt_2, Toolkit.lp62Cx8_cx_sqrt_inv_2, Toolkit.lp62Cx8_cx_sqrt_3, Toolkit.lp62Cx8_cx_sqrt_inv_3, Toolkit.lp62Cx8_cx_sqrt_4, Toolkit.lp62Cx8_cx_sqrt_inv_4, Toolkit.lp62Cx8_cx_sqrt_5, Toolkit.lp62Cx8_cx_sqrt_inv_5, Toolkit.lp62Cx8_cx_sqrt_6, Toolkit.lp62Cx8_cx_sqrt_inv_6, Toolkit.lp62Cx8_cx_sqrt_7, Toolkit.lp62Cx8_cx_sqrt_inv_7, Toolkit.lp62Cx8_cx_sqrt_8, Toolkit.lp62Cx8_cx_sqrt_inv_8, Toolkit.lp62Cx8_cx_sqrt_9, Toolkit.lp62Cx8_cx_sqrt_inv_9, Toolkit.lp62Cx8_cx_sqrt_10, Toolkit.lp62Cx8_cx_sqrt_inv_10, Toolkit.lp62Cx8_cx_sqrt_11, Toolkit.lp62Cx8_cx_sqrt_inv_11, Toolkit.lp62Cx8_cx_sqrt_12, Toolkit.lp62Cx8_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx8_cx_sqrt_eq_zero, Toolkit.lp62Cx8_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx8_cx_sqrt_2, Toolkit.lp62Cx8_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx8_cx_sqrt_3, Toolkit.lp62Cx8_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx8_cx_sqrt_4, Toolkit.lp62Cx8_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx8_cx_sqrt_5, Toolkit.lp62Cx8_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx8_cx_sqrt_6, Toolkit.lp62Cx8_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx8_cx_sqrt_7, Toolkit.lp62Cx8_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx8_cx_sqrt_8, Toolkit.lp62Cx8_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx8_cx_sqrt_9, Toolkit.lp62Cx8_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx8_cx_sqrt_10, Toolkit.lp62Cx8_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx8_cx_sqrt_11, Toolkit.lp62Cx8_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx8_cx_sqrt_12, Toolkit.lp62Cx8_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [Toolkit.r101, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx8_cx_sqrt_eq_zero, Toolkit.lp62Cx8_cx_sqrt_one, Toolkit.lp62Cx8_cx_sqrt_2, Toolkit.lp62Cx8_cx_sqrt_inv_2, Toolkit.lp62Cx8_cx_sqrt_3, Toolkit.lp62Cx8_cx_sqrt_inv_3, Toolkit.lp62Cx8_cx_sqrt_4, Toolkit.lp62Cx8_cx_sqrt_inv_4, Toolkit.lp62Cx8_cx_sqrt_5, Toolkit.lp62Cx8_cx_sqrt_inv_5, Toolkit.lp62Cx8_cx_sqrt_6, Toolkit.lp62Cx8_cx_sqrt_inv_6, Toolkit.lp62Cx8_cx_sqrt_7, Toolkit.lp62Cx8_cx_sqrt_inv_7, Toolkit.lp62Cx8_cx_sqrt_8, Toolkit.lp62Cx8_cx_sqrt_inv_8, Toolkit.lp62Cx8_cx_sqrt_9, Toolkit.lp62Cx8_cx_sqrt_inv_9, Toolkit.lp62Cx8_cx_sqrt_10, Toolkit.lp62Cx8_cx_sqrt_inv_10, Toolkit.lp62Cx8_cx_sqrt_11, Toolkit.lp62Cx8_cx_sqrt_inv_11, Toolkit.lp62Cx8_cx_sqrt_12, Toolkit.lp62Cx8_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx8_cx_sqrt_eq_zero, Toolkit.lp62Cx8_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx8_cx_sqrt_2, Toolkit.lp62Cx8_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx8_cx_sqrt_3, Toolkit.lp62Cx8_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx8_cx_sqrt_4, Toolkit.lp62Cx8_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx8_cx_sqrt_5, Toolkit.lp62Cx8_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx8_cx_sqrt_6, Toolkit.lp62Cx8_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx8_cx_sqrt_7, Toolkit.lp62Cx8_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx8_cx_sqrt_8, Toolkit.lp62Cx8_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx8_cx_sqrt_9, Toolkit.lp62Cx8_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx8_cx_sqrt_10, Toolkit.lp62Cx8_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx8_cx_sqrt_11, Toolkit.lp62Cx8_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx8_cx_sqrt_12, Toolkit.lp62Cx8_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((Toolkit.r101.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (1 : ℂ) else if s = "m" then (1 : ℂ) else if s = "n" then (1 : ℂ) else if s = "n2" then (2 : ℂ) else if s = "p" then (-2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [Toolkit.r101, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx8_cx_sqrt_eq_zero, Toolkit.lp62Cx8_cx_sqrt_one, Toolkit.lp62Cx8_cx_sqrt_2, Toolkit.lp62Cx8_cx_sqrt_inv_2, Toolkit.lp62Cx8_cx_sqrt_3, Toolkit.lp62Cx8_cx_sqrt_inv_3, Toolkit.lp62Cx8_cx_sqrt_4, Toolkit.lp62Cx8_cx_sqrt_inv_4, Toolkit.lp62Cx8_cx_sqrt_5, Toolkit.lp62Cx8_cx_sqrt_inv_5, Toolkit.lp62Cx8_cx_sqrt_6, Toolkit.lp62Cx8_cx_sqrt_inv_6, Toolkit.lp62Cx8_cx_sqrt_7, Toolkit.lp62Cx8_cx_sqrt_inv_7, Toolkit.lp62Cx8_cx_sqrt_8, Toolkit.lp62Cx8_cx_sqrt_inv_8, Toolkit.lp62Cx8_cx_sqrt_9, Toolkit.lp62Cx8_cx_sqrt_inv_9, Toolkit.lp62Cx8_cx_sqrt_10, Toolkit.lp62Cx8_cx_sqrt_inv_10, Toolkit.lp62Cx8_cx_sqrt_11, Toolkit.lp62Cx8_cx_sqrt_inv_11, Toolkit.lp62Cx8_cx_sqrt_12, Toolkit.lp62Cx8_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx8_cx_sqrt_eq_zero, Toolkit.lp62Cx8_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx8_cx_sqrt_2, Toolkit.lp62Cx8_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx8_cx_sqrt_3, Toolkit.lp62Cx8_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx8_cx_sqrt_4, Toolkit.lp62Cx8_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx8_cx_sqrt_5, Toolkit.lp62Cx8_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx8_cx_sqrt_6, Toolkit.lp62Cx8_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx8_cx_sqrt_7, Toolkit.lp62Cx8_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx8_cx_sqrt_8, Toolkit.lp62Cx8_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx8_cx_sqrt_9, Toolkit.lp62Cx8_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx8_cx_sqrt_10, Toolkit.lp62Cx8_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx8_cx_sqrt_11, Toolkit.lp62Cx8_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx8_cx_sqrt_12, Toolkit.lp62Cx8_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [Toolkit.r101, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [Toolkit.r101, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp62Cx8_cx_sqrt_eq_zero, Toolkit.lp62Cx8_cx_sqrt_one, Toolkit.lp62Cx8_cx_sqrt_2, Toolkit.lp62Cx8_cx_sqrt_inv_2, Toolkit.lp62Cx8_cx_sqrt_3, Toolkit.lp62Cx8_cx_sqrt_inv_3, Toolkit.lp62Cx8_cx_sqrt_4, Toolkit.lp62Cx8_cx_sqrt_inv_4, Toolkit.lp62Cx8_cx_sqrt_5, Toolkit.lp62Cx8_cx_sqrt_inv_5, Toolkit.lp62Cx8_cx_sqrt_6, Toolkit.lp62Cx8_cx_sqrt_inv_6, Toolkit.lp62Cx8_cx_sqrt_7, Toolkit.lp62Cx8_cx_sqrt_inv_7, Toolkit.lp62Cx8_cx_sqrt_8, Toolkit.lp62Cx8_cx_sqrt_inv_8, Toolkit.lp62Cx8_cx_sqrt_9, Toolkit.lp62Cx8_cx_sqrt_inv_9, Toolkit.lp62Cx8_cx_sqrt_10, Toolkit.lp62Cx8_cx_sqrt_inv_10, Toolkit.lp62Cx8_cx_sqrt_11, Toolkit.lp62Cx8_cx_sqrt_inv_11, Toolkit.lp62Cx8_cx_sqrt_12, Toolkit.lp62Cx8_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp62Cx8_cx_sqrt_eq_zero, Toolkit.lp62Cx8_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp62Cx8_cx_sqrt_2, Toolkit.lp62Cx8_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp62Cx8_cx_sqrt_3, Toolkit.lp62Cx8_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp62Cx8_cx_sqrt_4, Toolkit.lp62Cx8_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp62Cx8_cx_sqrt_5, Toolkit.lp62Cx8_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp62Cx8_cx_sqrt_6, Toolkit.lp62Cx8_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp62Cx8_cx_sqrt_7, Toolkit.lp62Cx8_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp62Cx8_cx_sqrt_8, Toolkit.lp62Cx8_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp62Cx8_cx_sqrt_9, Toolkit.lp62Cx8_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp62Cx8_cx_sqrt_10, Toolkit.lp62Cx8_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp62Cx8_cx_sqrt_11, Toolkit.lp62Cx8_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp62Cx8_cx_sqrt_12, Toolkit.lp62Cx8_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec105_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec105_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec105_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_2_3_4_r64 with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, n]], 0] -/
def rule68_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r64_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "p") (.int 0), .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.var "d") (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.int 0)]
  priority := 9231
  description := "rubi_1_2_3_4_r64 with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, n]], 0]"
  provenance := Helpers.integrationRec105_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:64" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#64"

/-- rubi_1_2_3_4_r61 with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, Multiply[2, n]]], 0] -/
def rule65_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_4_r61_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "p") (.int 0), .gt (.app2 .mul (.int (-1)) (.var "n")) (.var "m"),
    .ne (.pow (.var "d") (.int 2)) (.int 0),
    .ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.int 0)]
  priority := 9232
  description := "rubi_1_2_3_4_r61 with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, Multiply[2, n]]], 0]"
  provenance := Helpers.integrationRec105_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:61" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#61"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1234r64Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule68_nondegenerate.conditions rule68_nondegenerate.body rule68_nondegenerate.result rule68_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule68_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule68_nondegenerate])
  have gp := hc (.gt (.var "p") (.int 0)) (by simp [rule68_nondegenerate])
  have gm := hc (.gt (.int 0) (.var "m")) (by simp [rule68_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule68_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule68_nondegenerate, Defined, eval, hk_m, hk_p] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule68_nondegenerate, Defined, eval, hk_m, hk_p, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have hq : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hk : k < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; simp only [h_m, h_n] at gm
    exact ord _ _ (by push_cast; simpa using gm)
  have hA0 := hc (.ne (.app2 .mul (.var "d") (.var "e")) (.int 0)) (by simp [rule68_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec105_toInt?_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.int 0)) (by simp [rule68_nondegenerate])
  simp [Cond.Holds, Defined, eval, hk_n, Toolkit.integrationRec105_toInt?_two] at hA1
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have emn : I.toInt? (env "m" + env "n") = some (k + j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emn2 : I.toInt? (env "m" + 2 * env "n") = some (k + 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk0 : k < 0 := by omega
  have hf0 : env "f" ≠ 0 := by
    intro h; simp [h, e2', zero_zpow _ (show (j : ℤ) ≠ 0 by omega)] at hA1
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule68_nondegenerate.body → (env "f" * w) ≠ 0 ∧ (env "d" + env "e" * w ^ j) ≠ 0 := by
    intro w h
    simp [rule68_nondegenerate, Defined, eval, hk_m, hk_p, hk_n, e2, hsq, hj0, hj2, hq0, Toolkit.integrationRec105_toInt?_neg_one] at h
    first | exact ⟨mul_ne_zero (h.1.1 hk0).1 (h.1.1 hk0).2, h.2⟩ | exact ⟨mul_ne_zero (h.1 hk0).1 (h.1 hk0).2, h.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule68_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, e2', hsq, ep1, ep1', emn, emn2, hj0, hj2, hq1, Toolkit.integrationRec105_toInt?_neg_one, left_ne_zero_of_mul h1, right_ne_zero_of_mul h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rule68_nondegenerate, Defined, eval, recEnv, hk_n, e2', Toolkit.integrationRec105_toInt?_neg_one, Toolkit.integrationRec105_toInt?_two, hA0, hA1, hf0, zpow_ne_zero _ hf0]
  · simp only [rule68_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hE0, hD0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "e" + env "c" * env "d" * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, e2', hsq, ep1, ep1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ (q - 1) * (env "d" + env "e" * t ^ j)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, e2', hsq, ep1, ep1', emn, emn2, Toolkit.integrationRec105_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) rule68_nondegenerate.body = (env "f" * t) ^ k * (env "a" + env "c" * (t ^ j) ^ 2) ^ q * (env "d" + env "e" * t ^ j)⁻¹ := by
      simp [rule68_nondegenerate, eval, hk_m, hk_n, hk_p, e2, hsq, Toolkit.integrationRec105_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule68_nondegenerate.integrals.map (·.1)) Φ "x" w) rule68_nondegenerate.result) =
        fun w => 1 * (env "d" * env "e")⁻¹ * Φ "I1" w + -1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * (env "d" * env "e" * env "f" ^ j)⁻¹ * Φ "I2" w := by
      funext w
      simp [rule68_nondegenerate, eval, recEnv, hk_n, e2', Toolkit.integrationRec105_toInt?_neg_one, Toolkit.integrationRec105_toInt?_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [zpow_add₀ hE0 k (j), show (env "a" + env "c" * (t ^ j) ^ 2) ^ q = (env "a" + env "c" * (t ^ j) ^ 2) ^ (q - 1) * (env "a" + env "c" * (t ^ j) ^ 2) by
      rw [← Toolkit.integrationRec105_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "f" * t) ^ k = Ek
    rw [mul_zpow (env "f") t (j)]
    
    generalize (env "a" + env "c" * (t ^ j) ^ 2) ^ (q - 1) = Qp
    generalize env "f" ^ j = Fj at hA1 ⊢
    generalize t ^ j = Y at hD0 ⊢
    casesm* _ ∧ _
    field_simp
    ring

theorem rubi1234r61Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule65_nondegenerate.conditions rule65_nondegenerate.body rule65_nondegenerate.result rule65_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule65_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule65_nondegenerate])
  have gp := hc (.gt (.var "p") (.int 0)) (by simp [rule65_nondegenerate])
  have gm := hc (.gt (.app2 .mul (.int (-1)) (.var "n")) (.var "m")) (by simp [rule65_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule65_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule65_nondegenerate, Defined, eval, hk_m, hk_p] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule65_nondegenerate, Defined, eval, hk_m, hk_p, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have hq : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hk : k < -j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; simp only [h_m, h_n] at gm
    exact ord _ _ (by push_cast; simpa using gm)
  have hA0 := hc (.ne (.pow (.var "d") (.int 2)) (.int 0)) (by simp [rule65_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec105_toInt?_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.int 0)) (by simp [rule65_nondegenerate])
  simp [Cond.Holds, Defined, eval, hk_n, Toolkit.integrationRec105_toInt?_two] at hA1
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have emn : I.toInt? (env "m" + env "n") = some (k + j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have emn2 : I.toInt? (env "m" + 2 * env "n") = some (k + 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk0 : k < 0 := by omega
  have hf0 : env "f" ≠ 0 := by
    intro h; simp [h, e2', zero_zpow _ (show (2 * j : ℤ) ≠ 0 by omega)] at hA1
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule65_nondegenerate.body → (env "f" * w) ≠ 0 ∧ (env "d" + env "e" * w ^ j) ≠ 0 := by
    intro w h
    simp [rule65_nondegenerate, Defined, eval, hk_m, hk_p, hk_n, e2, hsq, hj0, hj2, hq0, Toolkit.integrationRec105_toInt?_neg_one] at h
    first | exact ⟨mul_ne_zero (h.1.1 hk0).1 (h.1.1 hk0).2, h.2⟩ | exact ⟨mul_ne_zero (h.1 hk0).1 (h.1 hk0).2, h.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule65_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, e2', hsq, ep1, ep1', emn, emn2, hj0, hj2, hq1, Toolkit.integrationRec105_toInt?_neg_one, left_ne_zero_of_mul h1, right_ne_zero_of_mul h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [rule65_nondegenerate, Defined, eval, recEnv, hk_n, e2', Toolkit.integrationRec105_toInt?_neg_one, Toolkit.integrationRec105_toInt?_two, hA0, hA1, hf0, zpow_ne_zero _ hf0]
  · simp only [rule65_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hE0, hD0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "d" + (env "b" * env "d" + -1 * env "a" * env "e") * t ^ j) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, e2', hsq, ep1, ep1']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 2 * j) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1) * (env "d" + env "e" * t ^ j)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, e2', hsq, ep1, ep1', emn, emn2, Toolkit.integrationRec105_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) rule65_nondegenerate.body = (env "f" * t) ^ k * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ q * (env "d" + env "e" * t ^ j)⁻¹ := by
      simp [rule65_nondegenerate, eval, hk_m, hk_n, hk_p, e2, hsq, Toolkit.integrationRec105_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule65_nondegenerate.integrals.map (·.1)) Φ "x" w) rule65_nondegenerate.result) =
        fun w => 1 * (env "d" ^ 2)⁻¹ * Φ "I1" w + (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * (env "d" ^ 2 * env "f" ^ (2 * j))⁻¹ * Φ "I2" w := by
      funext w
      simp [rule65_nondegenerate, eval, recEnv, hk_n, e2', Toolkit.integrationRec105_toInt?_neg_one, Toolkit.integrationRec105_toInt?_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [zpow_add₀ hE0 k (2 * j), show (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ q = (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) by
      rw [← Toolkit.integrationRec105_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "f" * t) ^ k = Ek
    rw [mul_zpow (env "f") t (2 * j)]
    rw [hsq t]
    generalize (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1) = Qp
    generalize env "f" ^ 2 * j = Fj at hA1 ⊢
    generalize t ^ j = Y at hD0 ⊢
    casesm* _ ∧ _
    field_simp
    ring

theorem rule68_nondegenerate_real : rule68_nondegenerate.Holds .real := rubi1234r64Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule68_nondegenerate_complex : rule68_nondegenerate.Holds .complex := rubi1234r64Nondeg_holds Interp.complex Interp.complex_lt_rat

theorem rule65_nondegenerate_real : rule65_nondegenerate.Holds .real := rubi1234r61Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule65_nondegenerate_complex : rule65_nondegenerate.Holds .complex := rubi1234r61Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = -3, d = 2, f = 2, m = 2, n = 1, n2 = 2, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1234r65_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule69_counterexample_real : ¬ rule69.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule69.conditions rule69.body rule69.result rule69.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" then (-3 : ℝ) else if s = "d" then (2 : ℝ) else if s = "f" then (2 : ℝ) else if s = "m" then (2 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (-2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule69, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule69, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule69.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then (-3 : ℝ) else if s = "d" then (2 : ℝ) else if s = "f" then (2 : ℝ) else if s = "m" then (2 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (-2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule69, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule69, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule69, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at a = -3, d = 3, f = 4, m = 3, n = 1, n2 = 2, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1234r68_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule72_listRule68_counterexample_real : ¬ rule72_listRule68.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule72_listRule68.conditions rule72_listRule68.body rule72_listRule68.result rule72_listRule68.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (-3 : ℝ) else if s = "d" then (3 : ℝ) else if s = "f" then (4 : ℝ) else if s = "m" then (3 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule72_listRule68, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule72_listRule68, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule72_listRule68.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (-3 : ℝ) else if s = "d" then (3 : ℝ) else if s = "f" then (4 : ℝ) else if s = "m" then (3 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (-3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule72_listRule68, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule72_listRule68, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule72_listRule68, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at a = -2, e = 1/2, f = 1, m = -2, n = 1, n2 = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1234r62_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule66_counterexample_real : ¬ rule66.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule66.conditions rule66.body rule66.result rule66.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (-2 : ℝ) else if s = "e" then ((1 : ℝ) / 2) else if s = "f" then (1 : ℝ) else if s = "m" then (-2 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule66, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule66, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule66.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (-2 : ℝ) else if s = "e" then ((1 : ℝ) / 2) else if s = "f" then (1 : ℝ) else if s = "m" then (-2 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule66, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule66, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule66, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at a = 1/2, c = -1/2, e = 1/2, f = 2, m = -1, n = 1, n2 = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1234r63_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule67_counterexample_real : ¬ rule67.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule67.conditions rule67.body rule67.result rule67.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "c" then ((-1 : ℝ) / 2) else if s = "e" then ((1 : ℝ) / 2) else if s = "f" then (2 : ℝ) else if s = "m" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule67, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule67, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule67.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "c" then ((-1 : ℝ) / 2) else if s = "e" then ((1 : ℝ) / 2) else if s = "f" then (2 : ℝ) else if s = "m" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else if s = "n2" then (2 : ℝ) else if s = "p" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule67, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule67, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule67, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = -3, b = -3, c = -1, e = -1, f = 1, m = -2, n = 1, n2 = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1234r61_counterexample_real and rubi1234r61_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule65_counterexample_real : ¬ rule65.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule65.conditions rule65.body rule65.result rule65.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "e" then -1 else if s = "m" then -2 else if s = "a" ∨ s = "b" then -3 else if s = "f" ∨ s = "n" then 1 else if s = "n2" ∨ s = "p" then 2 else 0) (1 : ℝ) (by simp [rule65, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule65, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule65.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" ∨ s = "e" then -1 else if s = "m" then -2 else if s = "a" ∨ s = "b" then -3 else if s = "f" ∨ s = "n" then 1 else if s = "n2" ∨ s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule65, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule65, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -3, b = -3, c = -1, e = -1, f = 1, m = -2, n = 1, n2 = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1234r61_counterexample_real and rubi1234r61_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule65_counterexample_complex : ¬ rule65.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule65.conditions rule65.body rule65.result rule65.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "e" then -1 else if s = "m" then -2 else if s = "a" ∨ s = "b" then -3 else if s = "f" ∨ s = "n" then 1 else if s = "n2" ∨ s = "p" then 2 else 0) (1 : ℂ) (by simp [rule65, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule65, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule65.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" ∨ s = "e" then -1 else if s = "m" then -2 else if s = "a" ∨ s = "b" then -3 else if s = "f" ∨ s = "n" then 1 else if s = "n2" ∨ s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule65, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule65, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 1, e = -2, f = 4, m = -1, n = 2, n2 = 4, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1234r64_counterexample_real and rubi1234r64_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule68_counterexample_real : ¬ rule68.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule68.conditions rule68.body rule68.result rule68.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" then -1 else if s = "e" then -2 else if s = "c" then 1 else if s = "n" ∨ s = "p" then 2 else if s = "f" ∨ s = "n2" then 4 else 0) (1 : ℝ) (by simp [rule68, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule68, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule68.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then -1 else if s = "e" then -2 else if s = "c" then 1 else if s = "n" ∨ s = "p" then 2 else if s = "f" ∨ s = "n2" then 4 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule68, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule68, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 1, e = -2, f = 4, m = -1, n = 2, n2 = 4, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1234r64_counterexample_real and rubi1234r64_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule68_counterexample_complex : ¬ rule68.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule68.conditions rule68.body rule68.result rule68.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" then -1 else if s = "e" then -2 else if s = "c" then 1 else if s = "n" ∨ s = "p" then 2 else if s = "f" ∨ s = "n2" then 4 else 0) (1 : ℂ) (by simp [rule68, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule68, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule68.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" then -1 else if s = "e" then -2 else if s = "c" then 1 else if s = "n" ∨ s = "p" then 2 else if s = "f" ∨ s = "n2" then 4 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule68, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule68, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 3, e = 2, m = 2, n = 1, n2 = 2, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1234r66_counterexample_real and rubi1234r66_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule70_counterexample_real : ¬ rule70.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule70.conditions rule70.body rule70.result rule70.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "n" then 1 else if s = "e" ∨ s = "m" ∨ s = "n2" then 2 else if s = "c" then 3 else 0) (1 : ℝ) (by simp [rule70, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule70, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule70.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "n" then 1 else if s = "e" ∨ s = "m" ∨ s = "n2" then 2 else if s = "c" then 3 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule70, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule70, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 3, e = 2, m = 2, n = 1, n2 = 2, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1234r66_counterexample_real and rubi1234r66_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule70_counterexample_complex : ¬ rule70.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule70.conditions rule70.body rule70.result rule70.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "n" then 1 else if s = "e" ∨ s = "m" ∨ s = "n2" then 2 else if s = "c" then 3 else 0) (1 : ℂ) (by simp [rule70, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule70, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule70.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "n" then 1 else if s = "e" ∨ s = "m" ∨ s = "n2" then 2 else if s = "c" then 3 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule70, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule70, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 4, d = 3, f = -1, m = 3, n = 2, n2 = 4, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1234r67_counterexample_real and rubi1234r67_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule71_counterexample_real : ¬ rule71.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule71.conditions rule71.body rule71.result rule71.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "f" then -1 else if s = "p" then -3 else if s = "n" then 2 else if s = "d" ∨ s = "m" then 3 else if s = "b" ∨ s = "n2" then 4 else 0) (1 : ℝ) (by simp [rule71, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule71, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule71.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "f" then -1 else if s = "p" then -3 else if s = "n" then 2 else if s = "d" ∨ s = "m" then 3 else if s = "b" ∨ s = "n2" then 4 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule71, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule71, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 4, d = 3, f = -1, m = 3, n = 2, n2 = 4, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1234r67_counterexample_real and rubi1234r67_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule71_counterexample_complex : ¬ rule71.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule71.conditions rule71.body rule71.result rule71.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "f" then -1 else if s = "p" then -3 else if s = "n" then 2 else if s = "d" ∨ s = "m" then 3 else if s = "b" ∨ s = "n2" then 4 else 0) (1 : ℂ) (by simp [rule71, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule71, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule71.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "f" then -1 else if s = "p" then -3 else if s = "n" then 2 else if s = "d" ∨ s = "m" then 3 else if s = "b" ∨ s = "n2" then 4 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule71, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule71, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.4 #57: rewriting as another integral. -/
theorem rubi1234r57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule61.conditions
      rule61.body rule61.result
      rule61.integrals := by
  intro env hcs t hF
  simp [rule61, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, -, hi2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz6 : a + b * W4 + c * W3 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rule61_fractional_real : rule61.HoldsF .real :=
  rubi1234r57_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule61_fractional_complex : rule61.HoldsF .complex :=
  rubi1234r57_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #58: rewriting as another integral. -/
theorem rubi1234r58_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule62.conditions
      rule62.body rule62.result
      rule62.integrals := by
  intro env hcs t hF
  simp [rule62, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, hi2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz5 : a + c * W3 = z5 at *
  field_simp

theorem rule62_fractional_real : rule62.HoldsF .real :=
  rubi1234r58_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule62_fractional_complex : rule62.HoldsF .complex :=
  rubi1234r58_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #73: rewriting as another integral. -/
theorem r1234c73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule73.conditions
      rule73.body rule73.result
      rule73.integrals := by
  intro env hcs t hF
  simp [rule73, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * W5 + c * W4 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rule73_fractional_real : rule73.HoldsF .real :=
  r1234c73_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule73_fractional_complex : rule73.HoldsF .complex :=
  r1234c73_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #70: rewriting as another integral. -/
theorem rubi1234r70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule74.conditions
      rule74.body rule74.result
      rule74.integrals := by
  intro env hcs t hF
  simp [rule74, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (a + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz5 : a + c * W4 = z5 at *
  field_simp

theorem rule74_fractional_real : rule74.HoldsF .real :=
  rubi1234r70_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule74_fractional_complex : rule74.HoldsF .complex :=
  rubi1234r70_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #61: one division step by `d + e x^n`. -/
theorem rubi1234r61Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule65_nondegenerate.conditions
      rule65_nondegenerate.body
      rule65_nondegenerate.result rule65_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule65_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, hd2, -⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, ⟨-, hN2⟩, hQ⟩, hN, hE⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (2 * N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  have hfM := K.int_defined f (2 * N) hf
  have hG0 : f ^ (2 * N) ≠ 0 := zpow_ne_zero _ hf
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  push_cast at hXi hQi hfM
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d ^ 2)⁻¹)).add
    (h2.const_mul ((c * d ^ 2 + -(b * d * e) + a * e ^ 2) * (d ^ 2 * f ^ (2 * N))⁻¹)) using 1
  rw [K.pow_eq (2 * N) hX0 (show m + 2 * (N : 𝕜) = m + ((2 * N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  have hFF : f ^ (2 * N) = (f ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, mul_zpow, hTT, hFF] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule65_nondegenerate_fractional_real : rule65_nondegenerate.HoldsF .real :=
  rubi1234r61Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule65_nondegenerate_fractional_complex : rule65_nondegenerate.HoldsF .complex :=
  rubi1234r61Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #64: one division step by `d + e x^n`, `b = 0`. -/
theorem rubi1234r64Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule68_nondegenerate.conditions
      rule68_nondegenerate.body
      rule68_nondegenerate.result rule68_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule68_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, ⟨hd, he⟩, -, -⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN2, hQ⟩, hN, hE⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXi hQi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add
    (h2.const_mul ((-(a * e ^ 2) + -(c * d ^ 2)) * (d * e * f ^ N)⁻¹)) using 1
  rw [K.pow_eq N hX0 (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule68_nondegenerate_fractional_real : rule68_nondegenerate.HoldsF .real :=
  rubi1234r64Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule68_nondegenerate_fractional_complex : rule68_nondegenerate.HoldsF .complex :=
  rubi1234r64Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #75: the substitution `u = 1 / x`. -/
theorem r1234c75_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule75.conditions rule75.body
      rule75.result rule75.integrals
      rule75.substs := by
  intro env hcs t hF
  simp [rule75, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  have e4 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, e3, e4, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N) + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N) + c * x ^ (-(2 * N))) t⁻¹ :=
      (((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a).add
        ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c)
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.int_defined_nhds hi (-N)
  have i2 := K.int_defined_nhds hi (-(2 * N))
  have i3 := K.int_defined_nhds hi (M + 2)
  push_cast at i1 i2 i3
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i3, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem rule75_fractional_real : rule75.HoldsF .real :=
  r1234c75_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule75_fractional_complex : rule75.HoldsF .complex :=
  r1234c75_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_3_4
