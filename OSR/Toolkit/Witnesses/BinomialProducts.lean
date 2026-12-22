module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Rubi.C1.S1_1_2_7.Proofs1
public import OSR.Rubi.C1.S1_1_2_8.Proofs4
public import OSR.Rubi.C1.S1_1_2_8.Proofs5
public import OSR.Rubi.C1.S1_1_2_9.Proofs2
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.C1.S1_1_3_6.Stated
public import OSR.Toolkit.Witnesses.Algebraic
public import OSR.Toolkit.Witnesses.General

@[expose] public section
noncomputable section

/-! Checks of rules (binomial products): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1123c18_active [CharZero K] (I : Interp K) : lp52AlgebraBounds_Active I r1123c18 := by
  let sample : String → K := fun s => if s="d" then 5 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1123c18,Defined,eval,Cond.Holds,sample,toInt_one,toInt_two]
  · filter_upwards with z
    projectNum [r1123c18,Defined,eval,sample,toInt_one,toInt_two]
  · projectNum [r1123c18,eval,sample,toInt_one,toInt_two]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1123c18_real_active : lp52AlgebraBounds_Active Interp.real r1123c18 := r1123c18_active _

theorem r1123c18_complex_active : lp52AlgebraBounds_Active Interp.complex r1123c18 := r1123c18_active _

end

section
open OSR OSR.Calculus Filter Topology

def lp53RefR4_r11 : CRule where
  id := "integration.release4173_5_3_4_r57"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:57"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "ImaginaryI") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "p"]
  priority := 5546
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#57", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem r11_counterexample_real : ¬ lp53RefR4_r11.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" lp53RefR4_r11.conditions lp53RefR4_r11.body lp53RefR4_r11.result lp53RefR4_r11.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "d" then (-1 : ℝ) else if s = "p" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [lp53RefR4_r11, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [lp53RefR4_r11, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [lp53RefR4_r11, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [lp53RefR4_r11, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_1_1_4_r38 with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked) -/
def rubi1114r38Nondeg : CRule where
  id := "integration.rubi_1_1_1_4_r38_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9005
  description := "rubi_1_1_1_4_r38 with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#38"

/-- rubi_1_1_1_3_r12 with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked) -/
def rubi1113r12Nondeg : CRule where
  id := "integration.rubi_1_1_1_3_r12_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9107
  description := "rubi_1_1_1_3_r12 with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#12"

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi1141r11_counterexample_real : ¬ rubi1141r11.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rubi1141r11.conditions rubi1141r11.body rubi1141r11.result rubi1141r11.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" then 1 else 0) (0 : ℝ) (by simp [rubi1141r11, Cond.Holds, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rubi1141r11, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rubi1141r11.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then 1 else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi1141r11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi1141r11, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #12** with `p > 0`: `(b e - a f) (c + d x) - (d e - c f) (a + b x) = (b c - a d) (e + f x)`. -/
theorem rubi1113r12Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rubi1113r12Nondeg.conditions rubi1113r12Nondeg.body rubi1113r12Nondeg.result rubi1113r12Nondeg.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi1113r12Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi1113r12Nondeg])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi1113r12Nondeg, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi1113r12Nondeg.body →
      (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi1113r12Nondeg, Defined, eval, hkp, toInt_neg_one] at h
    refine ⟨?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi1113r12Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi1113r12Nondeg, Defined, eval, recEnv, toInt_neg_one]
      first | done | exact hW | tauto | simp_all
  · simp only [rubi1113r12Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, e3, e4, e5, toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ (k - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e3, e4, e5, toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi1113r12Nondeg.body =
        (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [rubi1113r12Nondeg, eval, hkp, toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (rubi1113r12Nondeg.integrals.map (·.1)) Φ "x" w) rubi1113r12Nondeg.result) =
        fun w => (env "b" * env "e" + -1 * env "a" * env "f") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w + (-1 * (env "d" * env "e" + -1 * env "c" * env "f")) * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi1113r12Nondeg, eval, recEnv, toInt_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYE : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYE, mul_inv]
    have hU : (env "a" + env "b" * t) * (env "a" + env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.1
    have hV : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "e" + env "f" * t) ^ (k - 1) = Y
    generalize (env "a" + env "b" * t)⁻¹ = U at hU ⊢
    generalize (env "c" + env "d" * t)⁻¹ = V at hV ⊢
    generalize (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = u at hu ⊢
    linear_combination (Y * U * V * (env "e" + env "f" * t)) * hu - (Y * (env "b" * env "e" + -1 * env "a" * env "f") * u * U) * hV +
      (Y * (env "d" * env "e" + -1 * env "c" * env "f") * u * V) * hU

theorem rubi1113r12Nondeg_real : rubi1113r12Nondeg.Holds .real :=
  rubi1113r12Nondeg_holds Interp.real Interp.real_lt_rat

theorem rubi1113r12Nondeg_complex : rubi1113r12Nondeg.Holds .complex :=
  rubi1113r12Nondeg_holds Interp.complex Interp.complex_lt_rat

/-- **1.1.1.4 #38** with `p > 0`: `(b e - a f) (c + d x) - (d e - c f) (a + b x) = (b c - a d) (e + f x)`. -/
theorem rubi1114r38Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rubi1114r38Nondeg.conditions rubi1114r38Nondeg.body rubi1114r38Nondeg.result rubi1114r38Nondeg.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi1114r38Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi1114r38Nondeg])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi1114r38Nondeg, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | qg
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi1114r38Nondeg, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi1114r38Nondeg.body →
      (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ (qg < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [rubi1114r38Nondeg, Defined, eval, hkp, hkq, toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi1114r38Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0, hG0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, hkq, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0, hG0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, hkq, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi1114r38Nondeg, Defined, eval, recEnv, toInt_neg_one]
      first | done | exact hW | tauto | simp_all
  · simp only [rubi1114r38Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "g" + env "h" * t) ^ qg * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, e3, e4, e5, hkq, toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ (k - 1) * (env "g" + env "h" * t) ^ qg * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e3, e4, e5, hkq, toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi1114r38Nondeg.body =
        (env "e" + env "f" * t) ^ k * (env "g" + env "h" * t) ^ qg * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [rubi1114r38Nondeg, eval, hkp, hkq, toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (rubi1114r38Nondeg.integrals.map (·.1)) Φ "x" w) rubi1114r38Nondeg.result) =
        fun w => (env "b" * env "e" + -1 * env "a" * env "f") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w + (-1 * (env "d" * env "e" + -1 * env "c" * env "f")) * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi1114r38Nondeg, eval, recEnv, toInt_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYE : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYE, mul_inv]
    have hU : (env "a" + env "b" * t) * (env "a" + env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.1
    have hV : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.2.1
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "e" + env "f" * t) ^ (k - 1) = Y
    generalize (env "g" + env "h" * t) ^ qg = Z
    generalize (env "a" + env "b" * t)⁻¹ = U at hU ⊢
    generalize (env "c" + env "d" * t)⁻¹ = V at hV ⊢
    generalize (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = u at hu ⊢
    linear_combination ((Y * Z) * U * V * (env "e" + env "f" * t)) * hu - ((Y * Z) * (env "b" * env "e" + -1 * env "a" * env "f") * u * U) * hV +
      ((Y * Z) * (env "d" * env "e" + -1 * env "c" * env "f") * u * V) * hU

theorem rubi1114r38Nondeg_real : rubi1114r38Nondeg.Holds .real :=
  rubi1114r38Nondeg_holds Interp.real Interp.real_lt_rat

theorem rubi1114r38Nondeg_complex : rubi1114r38Nondeg.Holds .complex :=
  rubi1114r38Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi1212r40_counterexample_real : ¬ Rubi.S1_1_2_7.rule17_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S1_1_2_7.rule17_superseded.conditions Rubi.S1_1_2_7.rule17_superseded.body Rubi.S1_1_2_7.rule17_superseded.result Rubi.S1_1_2_7.rule17_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [Rubi.S1_1_2_7.rule17_superseded, Cond.Holds, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_2_7.rule17_superseded, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.S1_1_2_7.rule17_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_2_7.rule17_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_2_7.rule17_superseded, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, recEnv] at h <;> norm_num at h

theorem rubi1212r40_counterexample_complex : ¬ Rubi.S1_1_2_7.rule17_superseded.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" Rubi.S1_1_2_7.rule17_superseded.conditions Rubi.S1_1_2_7.rule17_superseded.body Rubi.S1_1_2_7.rule17_superseded.result Rubi.S1_1_2_7.rule17_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [Rubi.S1_1_2_7.rule17_superseded, Cond.Holds, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_2_7.rule17_superseded, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.S1_1_2_7.rule17_superseded.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_2_7.rule17_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_2_7.rule17_superseded, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, recEnv] at h <;> norm_num at h

theorem rubi1113r12_counterexample_real : ¬ Rubi.S1_1_1_3.listRule12_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S1_1_1_3.listRule12_superseded.conditions Rubi.S1_1_1_3.listRule12_superseded.body Rubi.S1_1_1_3.listRule12_superseded.result Rubi.S1_1_1_3.listRule12_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [Rubi.S1_1_1_3.listRule12_superseded, Cond.Holds, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_1_3.listRule12_superseded, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.S1_1_1_3.listRule12_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_1_3.listRule12_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_1_3.listRule12_superseded, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, recEnv] at h <;> norm_num at h

theorem rubi1113r12_counterexample_complex : ¬ Rubi.S1_1_1_3.listRule12_superseded.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" Rubi.S1_1_1_3.listRule12_superseded.conditions Rubi.S1_1_1_3.listRule12_superseded.body Rubi.S1_1_1_3.listRule12_superseded.result Rubi.S1_1_1_3.listRule12_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [Rubi.S1_1_1_3.listRule12_superseded, Cond.Holds, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_1_3.listRule12_superseded, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.S1_1_1_3.listRule12_superseded.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_1_3.listRule12_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_1_3.listRule12_superseded, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, recEnv] at h <;> norm_num at h

theorem rubi1114r38_counterexample_real : ¬ Rubi.S1_1_1_4.listRule38_superseded.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" Rubi.S1_1_1_4.listRule38_superseded.conditions Rubi.S1_1_1_4.listRule38_superseded.body Rubi.S1_1_1_4.listRule38_superseded.result Rubi.S1_1_1_4.listRule38_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [Rubi.S1_1_1_4.listRule38_superseded, Cond.Holds, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_1_4.listRule38_superseded, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.S1_1_1_4.listRule38_superseded.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_1_4.listRule38_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_1_4.listRule38_superseded, Defined, eval, Interp.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, recEnv] at h <;> norm_num at h

theorem rubi1114r38_counterexample_complex : ¬ Rubi.S1_1_1_4.listRule38_superseded.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" Rubi.S1_1_1_4.listRule38_superseded.conditions Rubi.S1_1_1_4.listRule38_superseded.body Rubi.S1_1_1_4.listRule38_superseded.result Rubi.S1_1_1_4.listRule38_superseded.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [Rubi.S1_1_1_4.listRule38_superseded, Cond.Holds, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.S1_1_1_4.listRule38_superseded, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.S1_1_1_4.listRule38_superseded.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.S1_1_1_4.listRule38_superseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.S1_1_1_4.listRule38_superseded, Defined, eval, Interp.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1125c10_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_5.rule10.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_5.rule10,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1125c3_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_5.rule3.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_5.rule3,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1134c55_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_3_4.rule55.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_3_4.rule55,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1136c39_sample  : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_1_3_6.rule39 := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="m" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_3_6.rule39,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_3_6.rule39,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_1_3_6.rule39,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1136c39_real_active : lp50AlgebraWitnesses_Active Interp.real Rubi.S1_1_3_6.rule39 := r1136c39_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem resonant_active : lp55QuadraticWitnesses_Active .real Rubi.S1_1_2_2.rule30 := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using intValue_real_intCast 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  have m : intValue? (-3:ℝ)=some (-3) := by simpa using intValue_real_intCast (-3)
  refine ⟨Rubi.S1_1_2_3.coeff 1 0 (-3),?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_2.rule30,Rubi.S1_1_2_3.coeff,Cond.Holds,Defined,eval,Interp.real,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Rubi.S1_1_2_2.rule30,Rubi.S1_1_2_3.coeff,Defined,eval,Interp.real,one,two,m,hv]
  · projectNum [Rubi.S1_1_2_2.rule30,Rubi.S1_1_2_3.coeff,eval,Interp.real,one,two,m]

theorem pole_active : lp55QuadraticWitnesses_Active .real Rubi.S1_1_2_8.rule21 := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using intValue_real_intCast 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  refine ⟨Rubi.S1_1_2_3.coeff 1 1 0,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule21,Rubi.S1_1_2_3.coeff,Cond.Holds,Defined,eval,Interp.real,two]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Rubi.S1_1_2_8.rule21,Rubi.S1_1_2_3.coeff,Defined,eval,Interp.real,one,two,neg,hv]
  · projectNum [Rubi.S1_1_2_8.rule21,Rubi.S1_1_2_3.coeff,eval,Interp.real,one,two,neg]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem r1126c13_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_6.rule13 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *

  · norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

theorem r1126c13_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule13 := r1126c13_sample _

theorem r1126c13_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_6.rule13 := r1126c13_sample _

theorem r1126c13Nondeg_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_6.rule13_nondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_6.rule13_nondegenerate,Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_6.rule13_nondegenerate,Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *

  · norm_num [Rubi.S1_1_2_6.rule13_nondegenerate,Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

theorem r1126c13Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule13_nondegenerate := r1126c13Nondeg_sample _

theorem r1126c13Nondeg_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_6.rule13_nondegenerate := r1126c13Nondeg_sample _

theorem r1126c13_zero [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" (Rubi.S1_1_2_6.rule13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule13.body Rubi.S1_1_2_6.rule13.result Rubi.S1_1_2_6.rule13.integrals := by
  let sample := fun s:String => if s="e" ∨ s="f" then 0 else (1:K)
  let first := eval I (Function.update sample "x" (1:K)) (Rubi.S1_1_2_6.rule13.integrals[0]).2
  let second := eval I (Function.update sample "x" (1:K)) (Rubi.S1_1_2_6.rule13.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:K) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *

  · intro j mem
    simp [Rubi.S1_1_2_6.rule13] at mem
    rcases mem with rfl|rfl
    · simpa [first,Rubi.S1_1_2_6.rule13] using (hasDerivAt_id (1:K)).const_mul first
    · simpa [second,Rubi.S1_1_2_6.rule13] using (hasDerivAt_id (1:K)).const_mul second
  · norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,recEnv]

theorem r1126c13_real_zero : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_6.rule13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule13.body Rubi.S1_1_2_6.rule13.result Rubi.S1_1_2_6.rule13.integrals := r1126c13_zero _

theorem r1126c13_complex_zero : ¬ AntiderivRecHolds Interp.complex "x" (Rubi.S1_1_2_6.rule13.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule13.body Rubi.S1_1_2_6.rule13.result Rubi.S1_1_2_6.rule13.integrals := r1126c13_zero _

theorem r1126c14_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule14 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1126c14_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule14 := r1126c14_sample

theorem r1126c14Nondeg_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule14_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_6.rule14_nondegenerate,Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_6.rule14_nondegenerate,Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.S1_1_2_6.rule14_nondegenerate,Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1126c14Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule14_nondegenerate := r1126c14Nondeg_sample

theorem r1126c14_zero  : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_6.rule14.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule14.body Rubi.S1_1_2_6.rule14.result Rubi.S1_1_2_6.rule14.integrals := by
  let sample := fun s:String => if s="e" ∨ s="f" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (Rubi.S1_1_2_6.rule14.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (Rubi.S1_1_2_6.rule14.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · intro j mem
    simp [Rubi.S1_1_2_6.rule14] at mem
    rcases mem with rfl|rfl
    · simpa [first,Rubi.S1_1_2_6.rule14] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,Rubi.S1_1_2_6.rule14] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero',recEnv]

theorem r1126c14_real_zero : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_6.rule14.conditions ++ [.eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]) Rubi.S1_1_2_6.rule14.body Rubi.S1_1_2_6.rule14.result Rubi.S1_1_2_6.rule14.integrals := r1126c14_zero

theorem r1128c43_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_8.rule43 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *

  · norm_num [Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

theorem r1128c43_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule43 := r1128c43_sample _

theorem r1128c43_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_8.rule43 := r1128c43_sample _

theorem r1128c43Nondeg_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_8.rule43_nondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule43_nondegenerate,Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.S1_1_2_8.rule43_nondegenerate,Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *

  · norm_num [Rubi.S1_1_2_8.rule43_nondegenerate,Rubi.S1_1_2_8.rule43,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

theorem r1128c43Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule43_nondegenerate := r1128c43Nondeg_sample _

theorem r1128c43Nondeg_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_8.rule43_nondegenerate := r1128c43Nondeg_sample _

theorem r1127c55_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_7.rule55 := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_7.rule55,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [Rubi.S1_1_2_7.rule55,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
    all_goals tauto
  · norm_num [Rubi.S1_1_2_7.rule55,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

theorem r1127c55_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_7.rule55 := r1127c55_sample _

theorem r1127c55_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_7.rule55 := r1127c55_sample _

theorem r1128c109_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_8.rule109 := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule109,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [Rubi.S1_1_2_8.rule109,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
    all_goals tauto
  · norm_num [Rubi.S1_1_2_8.rule109,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

theorem r1128c109_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule109 := r1128c109_sample _

theorem r1128c109_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_8.rule109 := r1128c109_sample _

theorem r1124c62_sample [CharZero K] (I : Interp K) : lp45AlgebraWitnesses_Active I Rubi.S1_1_2_4.rule62 := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule62,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z^2) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z^2) 1 ≠ 0)
    have h1 : ContinuousAt (fun z:K => 2+z^2) 1 := by fun_prop
    have v1 := h1.eventually_ne (by norm_num : (fun z:K => 2+z^2) 1 ≠ 0)
    filter_upwards [v0,v1] with z v0 v1
    norm_num [Rubi.S1_1_2_4.rule62,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
    all_goals tauto
  · norm_num [Rubi.S1_1_2_4.rule62,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

theorem r1124c62_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_4.rule62 := r1124c62_sample _

theorem r1124c62_complex_active : lp45AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_4.rule62 := r1124c62_sample _

theorem r1124c49_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_4.rule49 := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule49,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_4.rule49,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_1_2_4.rule49,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1124c49_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_4.rule49 := r1124c49_sample

theorem r1128c112_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule112 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1128c112_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule112 := r1128c112_sample

theorem r1128c112Nondeg_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule112_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule112_nondegenerate,Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule112_nondegenerate,Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.S1_1_2_8.rule112_nondegenerate,Rubi.S1_1_2_8.rule112,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1128c112Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule112_nondegenerate := r1128c112Nondeg_sample

theorem r1128c106_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule106 := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1128c106_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule106 := r1128c106_sample

theorem r1128c106Nondeg_sample  : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule106_nondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_8.rule106_nondegenerate,Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule106_nondegenerate,Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.S1_1_2_8.rule106_nondegenerate,Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem r1128c106Nondeg_real_active : lp45AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule106_nondegenerate := r1128c106Nondeg_sample

theorem r1128c106_dropd  : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_8.rule106.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.S1_1_2_8.rule106.body Rubi.S1_1_2_8.rule106.result Rubi.S1_1_2_8.rule106.integrals := by
  let sample := fun s:String => if s="d" then 0 else (1:ℝ)
  let first := eval Interp.real (Function.update sample "x" (1:ℝ)) (Rubi.S1_1_2_8.rule106.integrals[0]).2
  let second := eval Interp.real (Function.update sample "x" (1:ℝ)) (Rubi.S1_1_2_8.rule106.integrals[1]).2
  apply not_antiderivRecHolds_result sample (1:ℝ) ?_ ?_ (fun hole v => (if hole="I1" then first else second)*v) ?_ ?_
  · norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · intro j mem
    simp [Rubi.S1_1_2_8.rule106] at mem
    rcases mem with rfl|rfl
    · simpa [first,Rubi.S1_1_2_8.rule106] using (hasDerivAt_id (1:ℝ)).const_mul first
    · simpa [second,Rubi.S1_1_2_8.rule106] using (hasDerivAt_id (1:ℝ)).const_mul second
  · norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero',recEnv]

theorem r1128c106_real_dropd : ¬ AntiderivRecHolds Interp.real "x" (Rubi.S1_1_2_8.rule106.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.S1_1_2_8.rule106.body Rubi.S1_1_2_8.rule106.result Rubi.S1_1_2_8.rule106.integrals := r1128c106_dropd

theorem r1126c13_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_6.rule13.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_6.rule13,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem r1126c14_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_6.rule14.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_6.rule14,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem r1128c43_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_8.rule43.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_8.rule43,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem r1128c112_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_8.rule112.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_8.rule112,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem r1128c106_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_8.rule106.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_8.rule106,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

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

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1134c70_sample [CharZero K] (I : Interp K) : lp46AlgebraWitnesses_Active I Rubi.S1_1_3_4.rule70 := by
  let sample := fun s:String => if s="b" ∨ s="m" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_3_4.rule70,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_3_4.rule70,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_3_4.rule70,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1134c70_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_3_4.rule70 := r1134c70_sample _

theorem r1134c70_complex_active : lp46AlgebraWitnesses_Active Interp.complex Rubi.S1_1_3_4.rule70 := r1134c70_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1127c1_sample [CharZero K] (I : Interp K) : lp46AlgebraWitnesses_Active I Rubi.S1_1_2_7.rule1 := by
  let sample := fun s:String => if s="b" ∨ s="d" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1127c1_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_7.rule1 := r1127c1_sample _

theorem r1127c1_complex_active : lp46AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_7.rule1 := r1127c1_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1127c1Nondeg_sample [CharZero K] (I : Interp K) : lp46AlgebraWitnesses_Active I Rubi.S1_1_2_7.rule1_nondegenerate := by
  let sample := fun s:String => if s="b" ∨ s="d" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_7.rule1_nondegenerate,Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_2_7.rule1_nondegenerate,Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_2_7.rule1_nondegenerate,Rubi.S1_1_2_7.rule1,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1127c1Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_7.rule1_nondegenerate := r1127c1Nondeg_sample _

theorem r1127c1Nondeg_complex_active : lp46AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_7.rule1_nondegenerate := r1127c1Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1128c94_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule94 := by
  let sample := fun s:String => if s="n" then -1 else if s="d" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1128c94_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule94 := r1128c94_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1128c94Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule94_nondegenerate := by
  let sample := fun s:String => if s="n" then -1 else if s="d" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule94_nondegenerate,Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule94_nondegenerate,Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_8.rule94_nondegenerate,Rubi.S1_1_2_8.rule94,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1128c94Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule94_nondegenerate := r1128c94Nondeg_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1125c31_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule31 := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1125c31_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule31 := r1125c31_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1125c31Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule31_nondegenerate := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_5.rule31_nondegenerate,Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_5.rule31_nondegenerate,Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_5.rule31_nondegenerate,Rubi.S1_1_2_5.rule31,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1125c31Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule31_nondegenerate := r1125c31Nondeg_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1125c32_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule32 := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1125c32_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule32 := r1125c32_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1125c32Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule32_nondegenerate := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_5.rule32_nondegenerate,Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_5.rule32_nondegenerate,Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.S1_1_2_5.rule32_nondegenerate,Rubi.S1_1_2_5.rule32,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1125c32Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_5.rule32_nondegenerate := r1125c32Nondeg_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1126c19_sample [CharZero K] (I : Interp K) : lp46AlgebraWitnesses_Active I Rubi.S1_1_2_6.rule19 := by
  let sample := fun s:String => if s="m" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1126c19_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule19 := r1126c19_sample _

theorem r1126c19_complex_active : lp46AlgebraWitnesses_Active Interp.complex Rubi.S1_1_2_6.rule19 := r1126c19_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1126c19Nondeg_sample  : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule19_nondegenerate := by
  let sample := fun s:String => if s="m" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_6.rule19_nondegenerate,Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_6.rule19_nondegenerate,Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_1_2_6.rule19_nondegenerate,Rubi.S1_1_2_6.rule19,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1126c19Nondeg_real_active : lp46AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_6.rule19_nondegenerate := r1126c19Nondeg_sample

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
  · projectNum [Rubi.S1_1_1_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule2,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c2_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule2 := r1111c2_sample _

theorem r1111c2_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule2 := r1111c2_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1111c3_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule3 := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule3,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c3_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule3 := r1111c3_sample _

theorem r1111c3_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule3 := r1111c3_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1111c4_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule4 := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule4,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c4_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule4 := r1111c4_sample _

theorem r1111c4_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule4 := r1111c4_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1111c5_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule5 := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule5,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule5,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule5,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c5_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule5 := r1111c5_sample _

theorem r1111c5_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule5 := r1111c5_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1111c6_sample [CharZero K] (I : Interp K) : lp47AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule6 := by
  let sample := fun s:String => if s="c" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule6,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule6,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule6,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c6_real_active : lp47AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule6 := r1111c6_sample _

theorem r1111c6_complex_active : lp47AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule6 := r1111c6_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1111c9_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule9 := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c9_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule9 := r1111c9_sample _

theorem r1111c9_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule9 := r1111c9_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1111c9Nondeg_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule9_nondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule9_nondegenerate,Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule9_nondegenerate,Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule9_nondegenerate,Rubi.S1_1_1_1.rule9,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c9Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule9_nondegenerate := r1111c9Nondeg_sample _

theorem r1111c9Nondeg_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule9_nondegenerate := r1111c9Nondeg_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1129c3_sample  : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_9.rule3 := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_9.rule3,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_9.rule3,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.S1_1_2_9.rule3,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1129c3_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_9.rule3 := r1129c3_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1111c14_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule14 := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c14_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule14 := r1111c14_sample _

theorem r1111c14_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule14 := r1111c14_sample _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1111c14Nondeg_sample [CharZero K] (I : Interp K) : lp49AlgebraWitnesses_Active I Rubi.S1_1_1_1.rule14_nondegenerate := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_1_1.rule14_nondegenerate,Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]
  ·
    filter_upwards with z
    projectNum [Rubi.S1_1_1_1.rule14_nondegenerate,Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four] at *
  · projectNum [Rubi.S1_1_1_1.rule14_nondegenerate,Rubi.S1_1_1_1.rule14,Defined,eval,Cond.Holds,sample,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem r1111c14Nondeg_real_active : lp49AlgebraWitnesses_Active Interp.real Rubi.S1_1_1_1.rule14_nondegenerate := r1111c14Nondeg_sample _

theorem r1111c14Nondeg_complex_active : lp49AlgebraWitnesses_Active Interp.complex Rubi.S1_1_1_1.rule14_nondegenerate := r1111c14Nondeg_sample _

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1128c72_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_1_2_8.rule72.integrals[0].2) :
    env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_1_2_8.rule72,Interp.real,Defined,eval,im] at src
  grind

theorem r1128c52_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_1_2_8.rule52.integrals[0].2) :
    env "c"≠0 ∧ env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_1_2_8.rule52,Interp.real,Defined,eval,im] at src
  grind

theorem r1129c29_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_1_2_9.rule29.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_1_2_9.rule29,Interp.real,Defined,eval,im] at src
  grind

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]
open Filter Topology

theorem r1128c72Nondeg_varying : Varying Rubi.S1_1_2_8.rule72_nondegenerate := varying Rubi.S1_1_2_8.rule72_nondegenerate Rubi.S1_1_2_8.r1128c72Nondeg_weighted

theorem r1128c52Nondeg_varying : Varying Rubi.S1_1_2_8.rule52_nondegenerate := varying Rubi.S1_1_2_8.rule52_nondegenerate Rubi.S1_1_2_8.r1128c52Nondeg_weighted

theorem r1129c29Nondeg_varying : Varying Rubi.S1_1_2_9.rule29_nondegenerate := varying Rubi.S1_1_2_9.rule29_nondegenerate Rubi.S1_1_2_9.r1129c29Nondeg_weighted

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r1128c72_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule72 := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1128c72Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule72_nondegenerate := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule72_nondegenerate,Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule72_nondegenerate,Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.S1_1_2_8.rule72_nondegenerate,Rubi.S1_1_2_8.rule72,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1128c52_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule52 := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1128c52Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_8.rule52_nondegenerate := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule52_nondegenerate,Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule52_nondegenerate,Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.S1_1_2_8.rule52_nondegenerate,Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1128c52_without_d : ¬ Rubi.S1_1_2_8.rule52.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 0 else if s="b" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · refine ⟨Rubi.S1_1_2_8.rule52.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_1_2_8.rule52,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1129c29_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_9.rule29 := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1129c29Nondeg_real_active : lp51AlgebraWitnesses_Active Interp.real Rubi.S1_1_2_9.rule29_nondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_9.rule29_nondegenerate,Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_9.rule29_nondegenerate,Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.S1_1_2_9.rule29_nondegenerate,Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem r1129c29_without_e : ¬ Rubi.S1_1_2_9.rule29.Holds .real := by
  let sample := fun s:String => if s="n2" then 2 else if s="e" then 0 else if s="c" then 0 else (1:ℝ)
  apply not_antiderivRecHolds_integrand sample (1:ℝ) ?_ ?_ ?_
  · projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · refine ⟨Rubi.S1_1_2_9.rule29.integrals[0], List.getElem_mem .., ?_⟩
    projectNum [Rubi.S1_1_2_9.rule29,Defined,eval,Cond.Holds,sample,Interp.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

end

end OSR.Toolkit
