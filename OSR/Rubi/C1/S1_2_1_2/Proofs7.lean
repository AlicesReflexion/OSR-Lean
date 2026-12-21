module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_1.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec
public import OSR.Toolkit.IntegrationRec101
public import OSR.Toolkit.IntegrationRec119
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.IntegrationRec2
public import OSR.Toolkit.IntegrationRec23
public import OSR.Toolkit.IntegrationRec29
public import OSR.Toolkit.IntegrationRec306
public import OSR.Toolkit.IntegrationRec47
public import OSR.Toolkit.IntegrationRec57
public import OSR.Toolkit.LocalSimp.Lp37Algebra
public import OSR.Toolkit.Lp37Algebra
public import OSR.Toolkit.Lp61Cx1
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.IntegrationRec

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section
attribute [local simp] _root_.OSR.Toolkit.lp37Algebra_intTwo _root_.OSR.Toolkit.lp37Algebra_intOne _root_.OSR.Toolkit.lp37Algebra_intM _root_.OSR.Toolkit.intFour _root_.OSR.Toolkit.complexInv
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem listRule97_source_real : listRule97_source.Holds .real := by
  apply Toolkit.chain listRule97_source.body (listRule97_source.integrals[0]!).2 (listRule97_source.substs[0]!).2 (Toolkit.lp37Algebra_coefficient listRule97_source.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show listRule97_source.conditions[0]! ∈ listRule97_source.conditions by simp [listRule97_source])
  have g1 := guards _ (show listRule97_source.conditions[1]! ∈ listRule97_source.conditions by simp [listRule97_source])
  normalise [listRule97_source,Toolkit.lp37Algebra_coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 g1 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let Q (x:ℝ) := a+b*x+c*x^2
  let L := d+e*t
  let B := b*e + -(2*c*d)
  let N (x:ℝ) := 2*a*e+ -(b*d)+B*x
  let P := 4*c*d^2-4*b*d*e+4*a*e^2
  have pq : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have ln : L≠0 := source.2.1.self_of_nhds
  have discr : P*Q t-(N t)^2 = L^2*(4*a*c-b^2) := by dsimp [P,Q,N,B,L]; ring
  have dg : 4*a*c-b^2≠0 := by
    intro z; apply g0
    dsimp [a,b,c] at z
    linear_combination -z
  have dn := Toolkit.lp37Algebra_affineDeriv (2*a*e+ -(b*d)) B t
  have dq := S1_2_1.quadraticDeriv a b c t
  have D := S1_2_1.quotientChart (Q:=Q) (N:=N) (l:=L) (p:=P) (k:=-2) dq dn pq ln
    (discr ▸ mul_ne_zero (pow_ne_zero _ ln) dg) (by dsimp [P,Q,N,B,L]; ring)
  obtain ⟨near,v,hd,eqv⟩ := D
  refine ⟨?_,?_,v,?_,?_⟩
  · exact ⟨source.1,source.2.2⟩
  · simpa only [P,N,B,Q,a,b,c,d,e,sub_eq_add_neg] using near
  · exact hd
  · simpa only [N,B,Q,a,b,c,d,e,P,L,sub_eq_add_neg,mul_inv_rev,neg_mul] using eqv

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp61Cx1.rubi1212r81_counterexample_complex). -/
theorem listRule81_counterexample_complex : ¬ listRule81.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" listRule81.conditions listRule81.body listRule81.result listRule81.integrals listRule81.substs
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
  refine not_antiderivSubstHolds_integrand (fun s => if s = "c" then (-2 : ℂ) else if s = "d" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "c" then (-2 : ℂ) else if s = "d" then (1 : ℂ) else 0) (1 : ℂ) listRule81.body (by simp [listRule81, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [listRule81, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [listRule81, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [listRule81, Defined, eval, Interp.complex, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp61Cx1.rubi1212r80_counterexample_complex). -/
theorem listRule80_counterexample_complex : ¬ listRule80.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" listRule80.conditions listRule80.body listRule80.result listRule80.integrals listRule80.substs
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
  refine not_antiderivSubstHolds_integrand (fun s => if s = "b" then (2 : ℂ) else if s = "c" then (-2 : ℂ) else if s = "d" then (1 : ℂ) else 0) (2 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" then (2 : ℂ) else if s = "c" then (-2 : ℂ) else if s = "d" then (1 : ℂ) else 0) (2 : ℂ) listRule80.body (by simp [listRule80, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [listRule80, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [listRule80, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [listRule80, Defined, eval, Interp.complex, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx18.rubi1212r77_counterexample_complex). -/
theorem listRule77_counterexample_complex : ¬ listRule77.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule77.conditions listRule77.body listRule77.result listRule77.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (-3 : ℂ) else if s = "e" then (1 : ℂ) else if s = "m" then (3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (-3 : ℂ) else if s = "e" then (1 : ℂ) else if s = "m" then (3 : ℂ) else 0) (1 : ℂ) listRule77.body (by simp [listRule77, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [listRule77, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((listRule77.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (-3 : ℂ) else if s = "e" then (1 : ℂ) else if s = "m" then (3 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [listRule77, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [listRule77, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [listRule77, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_1_2_r77 with non-degeneracy conditions (numerically checked) -/
def listRule77_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r77_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:77"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "e")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12108
  description := "RUBI 1.2.1.2 #77"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:77" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#77"

/-- rubi_1_2_1_2_r102 with NeQ[Multiply[4, a, c, Add[p, 1]], 0] (numerically checked) -/
def listRule102_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r102_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:102"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.int 2)) (.var "c")) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.int 2)) (.var "c")) (.var "d")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9007
  description := "rubi_1_2_1_2_r102 with NeQ[Multiply[4, a, c, Add[p, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:102" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#102"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pfLinQuad_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule79.conditions listRule79.body listRule79.result
      listRule79.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.Statements.Helpers.detQ (.int 0)) (by simp [listRule79])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec_toInt?_two] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule79, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [listRule79, Defined, eval, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [listRule79, Defined, eval, recEnv, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two, hK]
  · simp only [listRule79, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [listRule79, Defined, eval, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two] at ht
    obtain ⟨hA, hB⟩ := ht
    have hfun : (fun w => eval I (recEnv env (listRule79.integrals.map (·.1)) Φ "x" w)
        listRule79.result) = fun w => env "e" ^ 2 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + 1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule79, eval, recEnv, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [listRule79, eval, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two]
    field_simp
    rw [div_eq_one_iff_eq (fun h => hK (by linear_combination h))]
    ring

theorem listRule79_real : listRule79.Holds .real := pfLinQuad_holds Interp.real

theorem listRule79_complex : listRule79.Holds .complex := pfLinQuad_holds Interp.complex

theorem pfLinTrinom_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule78.conditions listRule78.body listRule78.result
      listRule78.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.Statements.Helpers.detT (.int 0)) (by simp [listRule78])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec_toInt?_two] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule78, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [listRule78, Defined, eval, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [listRule78, Defined, eval, recEnv, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two, hK]
  · simp only [listRule78, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [listRule78, Defined, eval, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two] at ht
    obtain ⟨hA, hB⟩ := ht
    have hfun : (fun w => eval I (recEnv env (listRule78.integrals.map (·.1)) Φ "x" w)
        listRule78.result) = fun w => env "e" ^ 2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + 1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule78, eval, recEnv, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [listRule78, eval, Toolkit.integrationRec_toInt?_neg_one, Toolkit.integrationRec_toInt?_two]
    field_simp
    rw [div_eq_one_iff_eq (fun h => hK (by linear_combination h))]
    ring

theorem listRule78_real : listRule78.Holds .real := pfLinTrinom_holds Interp.real

theorem listRule78_complex : listRule78.Holds .complex := pfLinTrinom_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi_1_2_1_2_r96 with the non-degeneracy conditions of its result -/
def listRule96_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r96_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:96"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0), .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9192
  description := "rubi_1_2_1_2_r96 with the non-degeneracy conditions of its result"
  provenance := Toolkit.Helpers.integrationRec101_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:96" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#96"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1212r96Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule96_nondegenerate.conditions listRule96_nondegenerate.body listRule96_nondegenerate.result listRule96_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule96_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [listRule96_nondegenerate, Defined, eval, hk_m, hk_p, Toolkit.integrationRec101_toInt?_two] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have em1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em3 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule96_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule96_nondegenerate, Defined, eval, hk_m, hk_p, Toolkit.integrationRec101_toInt?_two] at h
    first | exact h | exact ⟨h.1, h.2⟩ | tauto
  have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hQd : HasDerivAt (fun w => (env "a" + env "c" * w ^ 2)) (env "c" * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
    convert this using 1
    norm_num
  have hne := hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule96_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec101_toInt?_two] at hne
  have hmeq := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [listRule96_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hmeq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [listRule96_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have ha0 : env "a" ≠ 0 := by intro h; simp [h] at hA0
  have hc0 : env "c" ≠ 0 := by intro h; simp [h] at hA0
  have hp0 : env "p" + 1 ≠ 0 := by intro h; simp [h] at hA0
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule96_nondegenerate])
  have hq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hkq : k = -2 * q - 2 := by
    have : (k : 𝕜) = ((-2 * q - 2 : ℤ) : 𝕜) := by push_cast; rw [← h_m, ← h_p]; linear_combination hmeq
    exact_mod_cast this
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule96_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨-, hQ⟩ := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.integrationRec101_toInt?_neg_one, Toolkit.integrationRec101_toInt?_two, hk2]
    first | exact fun _ => hQ (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨-, hQ⟩ := hBody w hw
    simp [listRule96_nondegenerate, Defined, eval, recEnv, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.integrationRec101_toInt?_neg_one, Toolkit.integrationRec101_toInt?_two, hk1, hA0]
    first | exact fun _ => hQ (by omega) | (trace_state; sorry)
  · simp only [listRule96_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 : (env "a" + env "c" * t ^ 2) ≠ 0 := (hBody t hF.self_of_nhds).2 (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 2) * (env "a" + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.integrationRec101_toInt?_neg_one, Toolkit.integrationRec101_toInt?_two]
    have hEF : eval I (Function.update env "x" t) listRule96_nondegenerate.body = (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [listRule96_nondegenerate, eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.integrationRec101_toInt?_neg_one, Toolkit.integrationRec101_toInt?_two]
    have hfun : (fun w => eval I (recEnv env (listRule96_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule96_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k - 1) * (env "a" * env "e" + -1 * env "c" * env "d" * w) * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (2 * env "a" * env "c" * (env "p" + 1))⁻¹ +
          (2 * env "p" + 3) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * (2 * env "a" * env "c" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule96_nondegenerate, eval, recEnv, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.integrationRec101_toInt?_neg_one, Toolkit.integrationRec101_toInt?_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ (Or.inr (by omega))) hDd
    have hP : HasDerivAt (fun w => env "a" * env "e" + -1 * env "c" * env "d" * w) (-1 * env "c" * env "d" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hQ0)) hQd
    refine ((((hDp.mul hP).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [show k - 1 - 1 = k - 2 by ring]
    rw [show (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) by rw [← Toolkit.integrationRec101_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring,
      show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) * (env "d" + env "e" * t) by
        rw [← Toolkit.integrationRec101_zpow_succ_of _ _ (Or.inr (by omega)), ← Toolkit.integrationRec101_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring,
      zpow_add_one₀ hQ0]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Dk
    generalize (env "a" + env "c" * t ^ 2) ^ q = Qp
    rw [h_m, h_p] at *
    rw [hkq]
    field_simp
    push_cast
    ring

theorem listRule96_nondegenerate_real : listRule96_nondegenerate.Holds .real := rubi1212r96Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule96_nondegenerate_complex : listRule96_nondegenerate.Holds .complex := rubi1212r96Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1212r93_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) :
    AntiderivRecHolds I "x" listRule93.conditions listRule93.body listRule93.result listRule93.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have icast : ∀ n : ℤ, n ≠ 0 → (n : 𝕜) ≠ 0 := by
    intro n hn h; have := hint n hn; rw [h, norm_zero] at this; linarith
  have hdisc0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule93])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec119_toInt?_two] at hdisc0
  have hdisc : (env "b" ^ 2 + -1 * 4 * env "a" * env "c") ≠ 0 := by intro h0; apply hdisc0; linear_combination h0
  have hD0 := hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule93])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec119_toInt?_two] at hD0
  have hD : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) ≠ 0 := by intro h0; apply hD0; linear_combination h0
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule93, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [listRule93, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hkq : k = -2 * q - 2 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [listRule93])
    simp [Cond.Holds, Defined, eval, h_m, h_p] at h
    have : ((k + 2 * q + 2 : ℤ) : 𝕜) = 0 := by push_cast; linear_combination h
    have := (icast (k + 2 * q + 2)).mt (not_not.2 this)
    omega
  have hq : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [listRule93])
    simp only [Cond.Holds, Defined, eval, true_and] at h; rw [h_p] at h; exact ord _ _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by have := icast 2 (by norm_num); push_cast at this; exact this
  have hk1 : (k : 𝕜) + 1 ≠ 0 := by
    have := icast (k + 1) (by omega); push_cast at this; exact this
  have hq1 : (q : 𝕜) + 1 ≠ 0 := by
    have := icast (q + 1) (by omega); push_cast at this; exact this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hk1
  have hp1' : env "p" + 1 ≠ 0 := by rw [h_p]; exact hq1
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2' : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1'' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2'' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : k < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule93.body → (env "d" + env "e" * w) ≠ 0 := by
    intro w h
    simp [listRule93, Defined, eval, hk_m, hk_p, Toolkit.integrationRec119_toInt?_two, hk0] at h
    first | exact h | exact h.1 | tauto
  have hL0 := hBody t hF.self_of_nhds
  have eL1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := zpow_add_one₀ hL0 k
  have eL2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) * (env "d" + env "e" * t) := by
    rw [← zpow_add_one₀ hL0, ← zpow_add_one₀ hL0]; congr 1; ring
  have eP1 : (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) * (env "a" + env "b" * t + env "c" * t ^ 2) := by
    rw [← Toolkit.integrationRec119_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
  have hLor : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k + 1 := Or.inl hL0
  have hPor : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := Or.inr (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule93, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, h1, show ¬ q < 0 by omega, show ¬ q - 1 < 0 by omega, show k < 0 by omega, show k + 1 < 0 by omega, show k + 2 < 0 by omega]
    first | done | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [listRule93, Defined, eval, recEnv, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, Toolkit.integrationRec119_toInt?_neg_one, h1, hdisc, hD, hdisc0, hD0, hk1, hq1, hm1', hp1', h2, show ¬ q < 0 by omega, show ¬ q - 1 < 0 by omega, show k < 0 by omega, show k + 1 < 0 by omega, show k + 2 < 0 by omega]
    first | done | (trace_state; sorry)
  · simp only [listRule93, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule93.integrals.map (·.1)) Φ "x" w) listRule93.result) =
        fun w => (-1 * (2 * (env "m" + 1) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2))⁻¹) * (env "d" + env "e" * w) ^ (k + 1) * (env "d" * env "b" + -1 * 2 * env "a" * env "e" + (2 * env "c" * env "d" + -1 * env "b" * env "e") * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q) + (env "p" * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * (2 * (env "m" + 1) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2))⁻¹) * Φ "I1" w := by
      funext w
      simp [listRule93, eval, recEnv, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, Toolkit.integrationRec119_toInt?_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | (trace_state; sorry)
    have hEF : eval I (Function.update env "x" t) listRule93.body = (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [listRule93, eval, hk_m, hk_p, Toolkit.integrationRec119_toInt?_two]
    rw [hfun, hEF]
    have hl : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hA : HasDerivAt (fun w => (env "d" * env "b" + -1 * 2 * env "a" * env "e" + (2 * env "c" * env "d" + -1 * env "b" * env "e") * w)) (2 * env "c" * env "d" + -1 * env "b" * env "e") t := by
      have := ((hasDerivAt_id t).const_mul (2 * env "c" * env "d" + -1 * env "b" * env "e")).const_add (env "d" * env "b" + -1 * 2 * env "a" * env "e")
      first | (convert this using 1 <;> simp) | (convert this using 1 <;> first | (funext w; simp; ring) | simp | ring)
    have hp : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + 2 * env "c" * t) t := by
      have h2 := (hasDerivAt_id t).pow 2
      convert ((((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")).add (h2.const_mul (env "c"))) using 1 <;> first | (funext w; simp) | (simp; ring)
    have hLk := (hasDerivAt_zpow (k + 1) _ hLor).comp t hl
    have hPq := (hasDerivAt_zpow (q) _ hPor).comp t hp
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 2) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two]
    refine ((((hLk.const_mul (-1 * (2 * (env "m" + 1) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2))⁻¹)).mul hA).mul hPq).add (hΦ'.const_mul (env "p" * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * (2 * (env "m" + 1) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [eL1, eL2, eP1]
    try rw [h_m]
    try rw [h_p]
    generalize (env "d" + env "e" * t) ^ k = Lk
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) = Pk
    generalize hhdisce : (env "b" ^ 2 + -1 * 4 * env "a" * env "c") = hdiscX at hdisc ⊢
    generalize hhDe : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) = hDX at hD ⊢
    field_simp
    subst hhdisce
    subst hhDe
    subst hkq
    push_cast
    ring

theorem rubi1212r94_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) :
    AntiderivRecHolds I "x" listRule94.conditions listRule94.body listRule94.result listRule94.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have icast : ∀ n : ℤ, n ≠ 0 → (n : 𝕜) ≠ 0 := by
    intro n hn h; have := hint n hn; rw [h, norm_zero] at this; linarith
  have hD0 := hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule94])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec119_toInt?_two] at hD0
  have hD : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) ≠ 0 := by intro h0; apply hD0; linear_combination h0
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule94, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [listRule94, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hkq : k = -2 * q - 2 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [listRule94])
    simp [Cond.Holds, Defined, eval, h_m, h_p] at h
    have : ((k + 2 * q + 2 : ℤ) : 𝕜) = 0 := by push_cast; linear_combination h
    have := (icast (k + 2 * q + 2)).mt (not_not.2 this)
    omega
  have hq : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [listRule94])
    simp only [Cond.Holds, Defined, eval, true_and] at h; rw [h_p] at h; exact ord _ _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by have := icast 2 (by norm_num); push_cast at this; exact this
  have hk1 : (k : 𝕜) + 1 ≠ 0 := by
    have := icast (k + 1) (by omega); push_cast at this; exact this
  have hq1 : (q : 𝕜) + 1 ≠ 0 := by
    have := icast (q + 1) (by omega); push_cast at this; exact this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hk1
  have hp1' : env "p" + 1 ≠ 0 := by rw [h_p]; exact hq1
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2' : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1'' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2'' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : k < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule94.body → (env "d" + env "e" * w) ≠ 0 := by
    intro w h
    simp [listRule94, Defined, eval, hk_m, hk_p, Toolkit.integrationRec119_toInt?_two, hk0] at h
    first | exact h | exact h.1 | tauto
  have hL0 := hBody t hF.self_of_nhds
  have eL1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := zpow_add_one₀ hL0 k
  have eL2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) * (env "d" + env "e" * t) := by
    rw [← zpow_add_one₀ hL0, ← zpow_add_one₀ hL0]; congr 1; ring
  have eP1 : (env "a" + env "c" * t ^ 2) ^ q = (env "a" + env "c" * t ^ 2) ^ (q - 1) * (env "a" + env "c" * t ^ 2) := by
    rw [← Toolkit.integrationRec119_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
  have hLor : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k + 1 := Or.inl hL0
  have hPor : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := Or.inr (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule94, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, h1, show ¬ q < 0 by omega, show ¬ q - 1 < 0 by omega, show k < 0 by omega, show k + 1 < 0 by omega, show k + 2 < 0 by omega]
    first | done | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [listRule94, Defined, eval, recEnv, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, Toolkit.integrationRec119_toInt?_neg_one, h1, hD, hD0, hk1, hq1, hm1', hp1', h2, show ¬ q < 0 by omega, show ¬ q - 1 < 0 by omega, show k < 0 by omega, show k + 1 < 0 by omega, show k + 2 < 0 by omega]
    first | done | (trace_state; sorry)
  · simp only [listRule94, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule94.integrals.map (·.1)) Φ "x" w) listRule94.result) =
        fun w => (-1 * (2 * (env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹) * (env "d" + env "e" * w) ^ (k + 1) * (-2 * env "a" * env "e" + 2 * env "c" * env "d" * w) * (env "a" + env "c" * w ^ 2) ^ (q) + (-1 * 4 * env "a" * env "c" * env "p" * (2 * (env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹) * Φ "I1" w := by
      funext w
      simp [listRule94, eval, recEnv, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, Toolkit.integrationRec119_toInt?_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | (trace_state; sorry)
    have hEF : eval I (Function.update env "x" t) listRule94.body = (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [listRule94, eval, hk_m, hk_p, Toolkit.integrationRec119_toInt?_two]
    rw [hfun, hEF]
    have hl : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hA : HasDerivAt (fun w => (-2 * env "a" * env "e" + 2 * env "c" * env "d" * w)) (2 * env "c" * env "d") t := by
      have := ((hasDerivAt_id t).const_mul (2 * env "c" * env "d")).const_add (-2 * env "a" * env "e")
      first | (convert this using 1 <;> simp) | (convert this using 1 <;> first | (funext w; simp; ring) | simp | ring)
    have hp : HasDerivAt (fun w => (env "a" + env "c" * w ^ 2)) (2 * env "c" * t) t := by
      have h2 := (hasDerivAt_id t).pow 2
      convert ((h2.const_mul (env "c")).const_add (env "a")) using 1 <;> first | (funext w; simp) | (simp; ring)
    have hLk := (hasDerivAt_zpow (k + 1) _ hLor).comp t hl
    have hPq := (hasDerivAt_zpow (q) _ hPor).comp t hp
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 2) * (env "a" + env "c" * t ^ 2) ^ (q - 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two]
    refine ((((hLk.const_mul (-1 * (2 * (env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹)).mul hA).mul hPq).add (hΦ'.const_mul (-1 * 4 * env "a" * env "c" * env "p" * (2 * (env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [eL1, eL2, eP1]
    try rw [h_m]
    try rw [h_p]
    generalize (env "d" + env "e" * t) ^ k = Lk
    generalize (env "a" + env "c" * t ^ 2) ^ (q - 1) = Pk
    generalize hhDe : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) = hDX at hD ⊢
    field_simp
    subst hhDe
    subst hkq
    push_cast
    ring

theorem rubi1212r95_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) :
    AntiderivRecHolds I "x" listRule95.conditions listRule95.body listRule95.result listRule95.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have icast : ∀ n : ℤ, n ≠ 0 → (n : 𝕜) ≠ 0 := by
    intro n hn h; have := hint n hn; rw [h, norm_zero] at this; linarith
  have hdisc0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule95])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec119_toInt?_two] at hdisc0
  have hdisc : (env "b" ^ 2 + -1 * 4 * env "a" * env "c") ≠ 0 := by intro h0; apply hdisc0; linear_combination h0
  have hD0 := hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule95])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec119_toInt?_two] at hD0
  have hD : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) ≠ 0 := by intro h0; apply hD0; linear_combination h0
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule95, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [listRule95, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hkq : k = -2 * q - 2 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [listRule95])
    simp [Cond.Holds, Defined, eval, h_m, h_p] at h
    have : ((k + 2 * q + 2 : ℤ) : 𝕜) = 0 := by push_cast; linear_combination h
    have := (icast (k + 2 * q + 2)).mt (not_not.2 this)
    omega
  have hq : q < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule95])
    simp only [Cond.Holds, Defined, eval, true_and] at h; rw [h_p] at h; exact ord _ _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by have := icast 2 (by norm_num); push_cast at this; exact this
  have hk1 : (k : 𝕜) + 1 ≠ 0 := by
    have := icast (k + 1) (by omega); push_cast at this; exact this
  have hq1 : (q : 𝕜) + 1 ≠ 0 := by
    have := icast (q + 1) (by omega); push_cast at this; exact this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hk1
  have hp1' : env "p" + 1 ≠ 0 := by rw [h_p]; exact hq1
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2' : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1'' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2'' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : 2 ≤ k := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule95.body → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule95, Defined, eval, hk_m, hk_p, Toolkit.integrationRec119_toInt?_two, show ¬ k < 0 by omega, show q < 0 by omega] at h
    first | exact h | exact h.2 | tauto
  have hP0 := hBody t hF.self_of_nhds
  have eL1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
    rw [← Toolkit.integrationRec119_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
  have eL0 : (env "d" + env "e" * t) ^ (k - 1 - 1) = (env "d" + env "e" * t) ^ (k - 2) := by congr 1; ring
  have eLk : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) * (env "d" + env "e" * t) := by
    rw [← Toolkit.integrationRec119_zpow_succ_of _ _ (Or.inr (by omega)), ← Toolkit.integrationRec119_zpow_succ_of _ _ (Or.inr (by omega))]; congr 1; ring
  have eP1 : (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q + 1) = (env "a" + env "b" * t + env "c" * t ^ 2) ^ q * (env "a" + env "b" * t + env "c" * t ^ 2) := Toolkit.integrationRec119_zpow_succ_of _ _ (Or.inl hP0)
  have hLor : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
  have hPor : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := Or.inl hP0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule95, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, h1, show ¬ k < 0 by omega, show ¬ k - 1 < 0 by omega, show ¬ k - 2 < 0 by omega, show q < 0 by omega, show q + 1 < 0 by omega]
    first | done | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [listRule95, Defined, eval, recEnv, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, Toolkit.integrationRec119_toInt?_neg_one, h1, hdisc, hD, hdisc0, hD0, hk1, hq1, hm1', hp1', h2, show ¬ k < 0 by omega, show ¬ k - 1 < 0 by omega, show ¬ k - 2 < 0 by omega, show q < 0 by omega, show q + 1 < 0 by omega]
    first | done | (trace_state; sorry)
  · simp only [listRule95, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule95.integrals.map (·.1)) Φ "x" w) listRule95.result) =
        fun w => (((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹) * (env "d" + env "e" * w) ^ (k - 1) * (env "d" * env "b" + -1 * 2 * env "a" * env "e" + (2 * env "c" * env "d" + -1 * env "b" * env "e") * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) + (-1 * 2 * (2 * env "p" + 3) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * ((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹) * Φ "I1" w := by
      funext w
      simp [listRule95, eval, recEnv, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two, Toolkit.integrationRec119_toInt?_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | (trace_state; sorry)
    have hEF : eval I (Function.update env "x" t) listRule95.body = (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [listRule95, eval, hk_m, hk_p, Toolkit.integrationRec119_toInt?_two]
    rw [hfun, hEF]
    have hl : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hA : HasDerivAt (fun w => (env "d" * env "b" + -1 * 2 * env "a" * env "e" + (2 * env "c" * env "d" + -1 * env "b" * env "e") * w)) (2 * env "c" * env "d" + -1 * env "b" * env "e") t := by
      have := ((hasDerivAt_id t).const_mul (2 * env "c" * env "d" + -1 * env "b" * env "e")).const_add (env "d" * env "b" + -1 * 2 * env "a" * env "e")
      first | (convert this using 1 <;> simp) | (convert this using 1 <;> first | (funext w; simp; ring) | simp | ring)
    have hp : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + 2 * env "c" * t) t := by
      have h2 := (hasDerivAt_id t).pow 2
      convert ((((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")).add (h2.const_mul (env "c"))) using 1 <;> first | (funext w; simp) | (simp; ring)
    have hLk := (hasDerivAt_zpow (k - 1) _ hLor).comp t hl
    have hPq := (hasDerivAt_zpow (q + 1) _ hPor).comp t hp
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 2) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em2, em1', em2', em1'', em2'', ep1, ep1', ep2, Toolkit.integrationRec119_toInt?_two]
    refine ((((hLk.const_mul (((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹)).mul hA).mul hPq).add (hΦ'.const_mul (-1 * 2 * (2 * env "p" + 3) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * ((env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [eL0, eL1, eLk, eP1]
    try rw [h_m]
    try rw [h_p]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Lk
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Pk
    generalize hhdisce : (env "b" ^ 2 + -1 * 4 * env "a" * env "c") = hdiscX at hdisc ⊢
    generalize hhDe : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) = hDX at hD ⊢
    field_simp
    subst hhdisce
    subst hhDe
    subst hkq
    push_cast
    ring

theorem listRule93_real : listRule93.Holds .real :=
  rubi1212r93_holds Interp.real Interp.real_lt_rat (fun n hn => by rw [Int.norm_cast_real, Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hn)

theorem listRule93_complex : listRule93.Holds .complex :=
  rubi1212r93_holds Interp.complex Interp.complex_lt_rat (fun n hn => by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Int.norm_cast_real, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn)

theorem listRule94_real : listRule94.Holds .real :=
  rubi1212r94_holds Interp.real Interp.real_lt_rat (fun n hn => by rw [Int.norm_cast_real, Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hn)

theorem listRule94_complex : listRule94.Holds .complex :=
  rubi1212r94_holds Interp.complex Interp.complex_lt_rat (fun n hn => by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Int.norm_cast_real, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn)

theorem listRule95_real : listRule95.Holds .real :=
  rubi1212r95_holds Interp.real Interp.real_lt_rat (fun n hn => by rw [Int.norm_cast_real, Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hn)

theorem listRule95_complex : listRule95.Holds .complex :=
  rubi1212r95_holds Interp.complex Interp.complex_lt_rat (fun n hn => by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Int.norm_cast_real, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, e = 1, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1212r102_counterexample_real and rubi1212r102_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule102_counterexample_real : ¬ listRule102.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule102.conditions listRule102.body listRule102.result listRule102.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [listRule102, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule102, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (fun h w => w * (((listRule102.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule102, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule102, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, e = 1, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1212r102_counterexample_real and rubi1212r102_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule102_counterexample_complex : ¬ listRule102.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule102.conditions listRule102.body listRule102.result listRule102.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [listRule102, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule102, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (fun h w => w * (((listRule102.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule102, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule102, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = -3, e = 1, m = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1212r77_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule77_counterexample_real : ¬ listRule77.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule77.conditions listRule77.body listRule77.result listRule77.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (-3 : ℝ) else if s = "e" then (1 : ℝ) else if s = "m" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [listRule77, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [listRule77, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((listRule77.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (-3 : ℝ) else if s = "e" then (1 : ℝ) else if s = "m" then (3 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [listRule77, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [listRule77, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [listRule77, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = -2, d = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined where it is evaluated for x = 1 (Lean theorem rubi1212r81_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule81_counterexample_real : ¬ listRule81.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" listRule81.conditions listRule81.body listRule81.result listRule81.integrals listRule81.substs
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
  refine not_antiderivSubstHolds_integrand (fun s => if s = "c" then (-2 : ℝ) else if s = "d" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [listRule81, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [listRule81, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [listRule81, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [listRule81, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

/-- counterexample: at b = 2, c = -2, d = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 2, but the integrand of the first integral in the result is not defined where it is evaluated for x = 2 (Lean theorem rubi1212r80_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule80_counterexample_real : ¬ listRule80.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" listRule80.conditions listRule80.body listRule80.result listRule80.integrals listRule80.substs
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
  refine not_antiderivSubstHolds_integrand (fun s => if s = "b" then (2 : ℝ) else if s = "c" then (-2 : ℝ) else if s = "d" then (1 : ℝ) else 0) (2 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [listRule80, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (2 : ℝ) - 1/16 < 2 by norm_num) (show (2 : ℝ) < 2 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [listRule80, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [listRule80, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [listRule80, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `∫ (d + e x)^m/(a + c x^2)` reduces for `m < -1`, in any interpretation
where `<` implies `≠`. -/
theorem linPowOverQuad_holds (I : Interp 𝕜) (hne : ∀ a b : 𝕜, I.lt a b → a ≠ b) :
    AntiderivRecHolds I "x" listRule83.conditions listRule83.body
      listRule83.result listRule83.integrals := by
  intro env hc t hF
  have hK := hc (listRule83.conditions.head!) (by simp [listRule83])
  simp [listRule83, Cond.Holds, Defined, eval, Toolkit.integrationRec2_toInt?_two] at hK
  have hlt := hc ((listRule83.conditions.drop 1).head!) (by simp [listRule83])
  simp [listRule83, Cond.Holds, Defined, eval] at hlt
  have hm1 : env "m" ≠ -1 := hne _ _ hlt
  rcases hk : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule83, Defined, eval, hk] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmk]; push_cast; ring)
  have hm10 : env "m" + 1 ≠ 0 := fun h => hm1 (by linear_combination h)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule83.body ↔
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ env "a" + env "c" * w ^ 2 ≠ 0 := by
    intro w
    simp [listRule83, Defined, eval, hk, Toolkit.integrationRec2_toInt?_two, Toolkit.integrationRec2_toInt?_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule83, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := (hD w).1 hw
    simp [Defined, eval, hk1, Toolkit.integrationRec2_toInt?_two, Toolkit.integrationRec2_toInt?_neg_one, h2]
    intro h; exact h1 (by omega)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := (hD w).1 hw
    simp [listRule83, Defined, eval, recEnv, hk1, Toolkit.integrationRec2_toInt?_two, Toolkit.integrationRec2_toInt?_neg_one, hm10, hK]
    intro h; exact h1 (by omega)
  · simp only [listRule83, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := (hD t).1 hF.self_of_nhds
    have hne' : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (h1 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hne').comp t
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))
    have hfun : (fun w => eval I (recEnv env (listRule83.integrals.map (·.1)) Φ "x" w)
        listRule83.result) = fun w =>
          env "e" * ((fun y => y ^ (k + 1)) ∘ fun w => env "d" + env "e" * w) w *
            ((env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹ +
          env "c" * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule83, eval, recEnv, hk1, Toolkit.integrationRec2_toInt?_two, Toolkit.integrationRec2_toInt?_neg_one]
    rw [hfun]
    refine (((hP.const_mul (env "e")).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    have hpow : (env "d" + env "e" * t) ^ (k + 1) =
        (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := by
      rcases eq_or_ne (env "d" + env "e" * t) 0 with h0 | h0
      · have hk0 : 0 ≤ k := by
          by_contra h; exact h1 (by omega) h0
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
        rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
      · exact zpow_add_one₀ h0 _
    simp [listRule83, eval, hk, hk1, Toolkit.integrationRec2_toInt?_two, Toolkit.integrationRec2_toInt?_neg_one]
    rw [hmk] at hm10 ⊢
    rw [hpow]
    have hK' : env "d" ^ 2 * env "c" + env "e" ^ 2 * env "a" ≠ 0 :=
      fun h => hK (by linear_combination h)
    have hQ' : t ^ 2 * env "c" + env "a" ≠ 0 := fun h => h2 (by linear_combination h)
    field_simp
    have hQi := mul_inv_cancel₀ hQ'
    linear_combination (-(env "e" ^ 2 * (env "d" + env "e" * t) ^ k)) * hQi

theorem listRule83_real : listRule83.Holds .real :=
  linPowOverQuad_holds Interp.real fun _ _ h => ne_of_lt h

theorem listRule83_complex : listRule83.Holds .complex :=
  linPowOverQuad_holds Interp.complex fun a b h hab => by
    simp only [Interp.complex] at h
    rw [hab] at h
    exact lt_irrefl _ h.2.2

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #101**: `(b + 2 c x)² - 4 c (a + b x + c x²) = b² - 4 a c`. -/
theorem linQuadPowEqReduce_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule101.conditions listRule101.body
      listRule101.result listRule101.integrals := by
  intro env hc t hF
  have hΔ := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul
    (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule101])
  have hE := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p")))
    (.int 3)) (.int 0)) (by simp [listRule101])
  have hG := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule101])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule101, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule101, Defined, eval, hkp] at h
  have hm := Toolkit.integrationRec23_toInt?_val hkm
  have hp := Toolkit.integrationRec23_toInt?_val hkp
  have hq1 : q < -1 := by
    have h := hG.2.2
    simp only [eval] at h
    rw [hp] at h
    have h' : I.lt ((q : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by simpa using h
    exact_mod_cast (hlt _ _).1 h'
  have hkq : k = -2 * q - 3 := by
    have h := hE.2.2
    simp [eval, hm, hp] at h
    have h' : ((k + 2 * q + 3 : ℤ) : 𝕜) = 0 := by push_cast; linear_combination h
    have := (Int.cast_eq_zero (α := 𝕜)).1 h'
    omega
  subst hkq
  have hΔv : env "b" ^ 2 + -(4 * env "a" * env "c") ≠ 0 := by
    have h := hΔ.2.2
    simpa [eval, Toolkit.integrationRec23_toInt?_two] using h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? (env "p" + 1) = some (q + 1) := T _ _ (by rw [hp]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1) = some (-2 * q - 4) := T _ _ (by rw [hm]; push_cast; ring)
  have e3 : I.toInt? (env "m" - 1) = some (-2 * q - 4) := T _ _ (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule101.body →
      env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0 := by
    intro w h
    simp [listRule101, Defined, eval, hkm, hkp, Toolkit.integrationRec23_toInt?_two] at h
    exact h.2 (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule101, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQ := hD w hw
    simp [Defined, eval, e1, e2, e3, Toolkit.integrationRec23_toInt?_two, hQ]
    intro h
    omega
  · filter_upwards [hF] with w hw
    have hQ := hD w hw
    simp [listRule101, Defined, eval, recEnv, hkm, e1, e2, e3, Toolkit.integrationRec23_toInt?_two, Toolkit.integrationRec23_toInt?_neg_one, hQ,
      hΔv]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have h1 : ((q + 1 : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast (show q + 1 ≠ 0 by omega)
    rw [hp]
    push_cast at h1
    exact h1
  · simp only [listRule101, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQt := hD t hF.self_of_nhds
    have hfun : (fun v => eval I (recEnv env (listRule101.integrals.map (·.1)) Φ "x" v)
        listRule101.result) = fun w =>
          (env "d" + env "e" * w) ^ (-2 * q - 3) * (env "b" + 2 * env "c" * w) *
            (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) *
            ((env "p" + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")))⁻¹ +
          env "m" * (2 * env "c" * env "d" + -(env "b" * env "e")) *
            ((env "p" + 1) * (env "b" ^ 2 + -(4 * env "a" * env "c")))⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule101, eval, recEnv, hkm, e1, Toolkit.integrationRec23_toInt?_two, Toolkit.integrationRec23_toInt?_neg_one]
    rw [hfun]
    have hL : HasDerivAt (fun w => env "d" + env "e" * w) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hB : HasDerivAt (fun w => env "b" + 2 * env "c" * w) (2 * env "c") t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * env "c")).const_add (env "b")
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" + env "c" * (2 * t)) t := by
      refine ((((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        ((hasDerivAt_pow 2 t).const_mul (env "c"))).congr_deriv ?_
      simp
    have hPL := (hasDerivAt_zpow (-2 * q - 3) (env "d" + env "e" * t) (Or.inr (by omega))).comp t hL
    have hPQ := (hasDerivAt_zpow (q + 1) (env "a" + env "b" * t + env "c" * t ^ 2)
      (Or.inl hQt)).comp t hQd
    refine ((((hPL.mul hB).mul hPQ).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    have f1 : I.toInt? (-(2 * (q : 𝕜)) - 3 + -1) = some (-2 * q - 4) := T _ _ (by push_cast; ring)
    have f2 : I.toInt? ((q : 𝕜) + 1) = some (q + 1) := T _ _ (by push_cast; ring)
    have f3 : I.toInt? (-(2 * (q : 𝕜)) - 3) = some (-2 * q - 3) := T _ _ (by push_cast; ring)
    simp only [Function.comp_def]
    simp [listRule101, eval, hkm, hkp, e1, e2, e3, Toolkit.integrationRec23_toInt?_two, Toolkit.integrationRec23_toInt?_neg_one, hm, hp,
      f1, f2, f3, I.toInt?_cast]
    have hq0 : (q : 𝕜) + 1 ≠ 0 := by
      have h1 : ((q + 1 : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast (show q + 1 ≠ 0 by omega)
      push_cast at h1
      exact h1
    rw [show -(2 * q) - 3 - 1 = -(2 * q) - 4 by ring,
      show -(2 * q) - 3 = -(2 * q) - 4 + 1 by ring,
      Toolkit.integrationRec23_zpow_succ_of (env "d" + env "e" * t) _ (Or.inr (by omega)),
      Toolkit.integrationRec23_zpow_succ_of (env "a" + env "b" * t + env "c" * t ^ 2) q (Or.inl hQt)]
    have hΔs : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
      intro h; apply hΔv; linear_combination h
    have hΔt : -(env "a" * env "c" * 4) + env "b" ^ 2 ≠ 0 := by
      intro h; apply hΔv; linear_combination h
    have hΔu : env "b" ^ 2 + -(env "c" * env "a" * 4) ≠ 0 := by
      intro h; apply hΔv; linear_combination h
    field_simp [hΔv, hΔs, hΔt, hq0]
    ring

theorem listRule101_real : listRule101.Holds .real :=
  linQuadPowEqReduce_holds Interp.real Interp.real_lt_rat

theorem listRule101_complex : listRule101.Holds .complex :=
  linQuadPowEqReduce_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem integrationRec23_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec23_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec23_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationRec23_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem integrationRec23_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationRec23_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem integrationRec23_ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem integrationRec23_ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

theorem integrationRec23_ivex2 : ∃ n, intValue? (2 : α) = some n ∧ 0 ≤ n := ⟨2, Toolkit.integrationRec23_iv2, by norm_num⟩

theorem integrationRec23_ivexInt (z : ℤ) : ∃ n, intValue? (z : α) = some n := ⟨z, intValue?_intCast z⟩

theorem integrationRec23_ivexm1 : ∃ n, intValue? (-1 : α) = some n := ⟨_, Toolkit.integrationRec23_ivm1⟩

theorem integrationRec23_ivexm4 : ∃ n, intValue? (-4 : α) = some n := ⟨_, Toolkit.integrationRec23_ivm4⟩

theorem integrationRec23_ivexm6 : ∃ n, intValue? (-6 : α) = some n := ⟨_, Toolkit.integrationRec23_ivm6⟩

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = 1, e = 1, m = -1, p = -1 and the other metavariables 0 the conditions hold and the integrand 1/(x (1 + x)) is defined near x = 1, but the result divides by m + 1 = 0 (Lean theorems rubi1212r103_counterexample_real and rubi1212r103_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule103_counterexample_real : ¬ listRule103.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule103.conditions listRule103.body listRule103.result listRule103.integrals
  have hq : ∀ᶠ w in 𝓝 (1 : ℝ), 1 + w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℝ => 1 + w) 1 := by fun_prop
    exact hc.eventually_ne (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "p" then -1 else if s = "a" ∨ s = "b" ∨ s = "e" then 1 else 0) (1 : ℝ) (by simp [listRule103, Cond.Holds, Defined, eval, Interp.real, integrationRec23_iv0, integrationRec23_iv1, Toolkit.integrationRec23_iv2, integrationRec23_iv3, integrationRec23_iv4, Toolkit.integrationRec23_ivm1, integrationRec23_ivm2, integrationRec23_ivm3, integrationRec23_ivnat, integrationRec23_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num), hq] with w hw hw2; simp [listRule103, Defined, eval, Interp.real, integrationRec23_iv0, integrationRec23_iv1, Toolkit.integrationRec23_iv2, integrationRec23_iv3, integrationRec23_iv4, Toolkit.integrationRec23_ivm1, integrationRec23_ivm2, integrationRec23_ivm3, integrationRec23_ivnat, integrationRec23_ivneg, hw, hw2])
    (fun h w => w * (((listRule103.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" ∨ s = "p" then -1 else if s = "a" ∨ s = "b" ∨ s = "e" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule103, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule103, Defined, eval, Interp.real, integrationRec23_iv0, integrationRec23_iv1, Toolkit.integrationRec23_iv2, integrationRec23_iv3, integrationRec23_iv4, Toolkit.integrationRec23_ivm1, integrationRec23_ivm2, integrationRec23_ivm3, integrationRec23_ivnat, integrationRec23_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = 1, e = 1, m = -1, p = -1 and the other metavariables 0 the conditions hold and the integrand 1/(x (1 + x)) is defined near x = 1, but the result divides by m + 1 = 0 (Lean theorems rubi1212r103_counterexample_real and rubi1212r103_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule103_counterexample_complex : ¬ listRule103.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule103.conditions listRule103.body listRule103.result listRule103.integrals
  have hq : ∀ᶠ w in 𝓝 (1 : ℂ), 1 + w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => 1 + w) 1 := by fun_prop
    exact hc.eventually_ne (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "p" then -1 else if s = "a" ∨ s = "b" ∨ s = "e" then 1 else 0) (1 : ℂ) (by simp [listRule103, Cond.Holds, Defined, eval, Interp.complex, integrationRec23_iv0, integrationRec23_iv1, Toolkit.integrationRec23_iv2, integrationRec23_iv3, integrationRec23_iv4, Toolkit.integrationRec23_ivm1, integrationRec23_ivm2, integrationRec23_ivm3, integrationRec23_ivnat, integrationRec23_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num), hq] with w hw hw2; simp [listRule103, Defined, eval, Interp.complex, integrationRec23_iv0, integrationRec23_iv1, Toolkit.integrationRec23_iv2, integrationRec23_iv3, integrationRec23_iv4, Toolkit.integrationRec23_ivm1, integrationRec23_ivm2, integrationRec23_ivm3, integrationRec23_ivnat, integrationRec23_ivneg, hw, hw2])
    (fun h w => w * (((listRule103.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" ∨ s = "p" then -1 else if s = "a" ∨ s = "b" ∨ s = "e" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule103, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule103, Defined, eval, Interp.complex, integrationRec23_iv0, integrationRec23_iv1, Toolkit.integrationRec23_iv2, integrationRec23_iv3, integrationRec23_iv4, Toolkit.integrationRec23_ivm1, integrationRec23_ivm2, integrationRec23_ivm3, integrationRec23_ivnat, integrationRec23_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 2, e = 2, m = 2, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1212r96_counterexample_real and rubi1212r96_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule96_counterexample_real : ¬ listRule96.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule96.conditions listRule96.body listRule96.result listRule96.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "m" then 2 else 0) (1 : ℝ) (by simp [listRule96, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule96, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule96.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "m" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule96, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule96, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 2, e = 2, m = 2, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1212r96_counterexample_real and rubi1212r96_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule96_counterexample_complex : ¬ listRule96.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule96.conditions listRule96.body listRule96.result listRule96.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "m" then 2 else 0) (1 : ℂ) (by simp [listRule96, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule96, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule96.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -2 else if s = "a" ∨ s = "e" ∨ s = "m" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule96, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule96, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI listRule77_nondegenerate: explicit term by the symbolic derivative. -/
theorem listRule77_nondegenerate_real : listRule77_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule77_nondegenerate.conditions listRule77_nondegenerate.body listRule77_nondegenerate.result listRule77_nondegenerate.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (listRule77_nondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [listRule77_nondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℝ) := (Interp.real.toInt?_eq _ _).1 hkm
  have hom1 : Interp.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.real.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.real.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.real.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.real.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [listRule77_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [listRule77_nondegenerate, Defined, eval, hm1, h2, hem, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule77_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc0
  have hc2 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [listRule77_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  try simp only [hem] at hc0 hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [eval, Ok, Expr.varList, hm1, hc2, hem, hqm1]
    rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc2, hem, hqm1]
    rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.real, listRule77_nondegenerate, eval, Ok, Expr.varList, hm1, h2, hem, hqm3]
    rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> simp_all
  · simp [listRule77_nondegenerate, Defined, eval, hm1, h2, hem, hqm3]
    simp_all
  · simp [listRule77_nondegenerate, eval, d, hm1, h2, hm11, hem, hwm11, hqm1, hqm3, Interp.toInt?_cast]
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try rw [show (km + -1 + -1 : ℤ) = km + -2 by ring]
    have hz0 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ km + -2 := by
      exact Or.inr (by omega)
    try rw [show (env "d" + (env "e" * t)) ^ (km) = (env "d" + (env "e" * t)) ^ (km + -2) * (env "d" + (env "e" * t)) ^ 2 from by
      have := Toolkit.integrationRec306_zsplit ((env "d" + (env "e" * t))) (km + -2) 2 hz0
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    try generalize (env "d" + (env "e" * t)) ^ (km + -2) = P0
    try casesm* _ ∧ _
    field_simp
    grind

set_option maxHeartbeats 1000000 in
/-- RUBI listRule77_nondegenerate: explicit term by the symbolic derivative. -/
theorem listRule77_nondegenerate_complex : listRule77_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" listRule77_nondegenerate.conditions listRule77_nondegenerate.body listRule77_nondegenerate.result listRule77_nondegenerate.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine antiderivRec_open Calc.complex _ (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (listRule77_nondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [listRule77_nondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkm
  have hom1 : Interp.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [listRule77_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, hem, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [listRule77_nondegenerate, Defined, eval, hm1, h2, hem, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule77_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc0
  have hc2 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [listRule77_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  try simp only [hem] at hc0 hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [eval, Ok, Expr.varList, hm1, hc2, hem, hqm1]
    rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, hc2, hem, hqm1]
    rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.complex, listRule77_nondegenerate, eval, Ok, Expr.varList, hm1, h2, hem, hqm3]
    rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> simp_all
  · simp [listRule77_nondegenerate, Defined, eval, hm1, h2, hem, hqm3]
    simp_all
  · simp [listRule77_nondegenerate, eval, d, hm1, h2, hm11, hem, hwm11, hqm1, hqm3, Interp.toInt?_cast]
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try rw [show (km + -1 + -1 : ℤ) = km + -2 by ring]
    have hz0 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ km + -2 := by
      exact Or.inr (by omega)
    try rw [show (env "d" + (env "e" * t)) ^ (km) = (env "d" + (env "e" * t)) ^ (km + -2) * (env "d" + (env "e" * t)) ^ 2 from by
      have := Toolkit.integrationRec306_zsplit ((env "d" + (env "e" * t))) (km + -2) 2 hz0
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    try generalize (env "d" + (env "e" * t)) ^ (km + -2) = P0
    try casesm* _ ∧ _
    field_simp
    grind

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.2 #103 with a non-degeneracy condition -/
def listRule103_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r103_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:103"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0),
    .ne (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)]
  priority := 73103
  description := "RUBI 1.2.1.2 #103 with a non-degeneracy condition"
  provenance := Helpers.integrationRec47_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:103" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#103"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #103** with `(m + 1) (c d² - b d e + a e²) ≠ 0`. -/
theorem rubi1212r103Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule103_nondegenerate.conditions listRule103_nondegenerate.body listRule103_nondegenerate.result listRule103_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "m" + 1) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [listRule103_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec47_toInt?_two] using h
  have h2 : env "m" + 2 * env "p" + 3 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [listRule103_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hP : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) ≠ 0 := right_ne_zero_of_mul hW
  have h2P : (2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) ≠ 0 := mul_ne_zero two_ne_zero hP
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule103_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule103_nondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule103_nondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule103_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec47_toInt?_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule103_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [Defined, eval, hkm1, hkp, Toolkit.integrationRec47_toInt?_two]
    exact ⟨fun h => h1 (by omega), h2⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [listRule103_nondegenerate, Defined, eval, recEnv, hkm1, hkp1, Toolkit.integrationRec47_toInt?_neg_one, Toolkit.integrationRec47_toInt?_two]
    have hP' : ¬env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2 = 0 :=
      fun h => hP (by linear_combination h)
    exact ⟨⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, left_ne_zero_of_mul hW, hP'⟩, hP'⟩
  · simp only [listRule103_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule103_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule103_nondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * ((env "m" + 1) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2))⁻¹ +
          (2 * env "c" * env "d" + -1 * env "b" * env "e") * (2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule103_nondegenerate, eval, recEnv, hkm1, hkp1, Toolkit.integrationRec47_toInt?_neg_one, Toolkit.integrationRec47_toInt?_two]
    rw [hfun]
    have hA : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    have hEF : eval I (Function.update env "x" t) listRule103_nondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [listRule103_nondegenerate, eval, hkm, hkp, Toolkit.integrationRec47_toInt?_two]
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkm1, hkp, Toolkit.integrationRec47_toInt?_two]
    rw [hEF]
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).const_mul (env "e")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).add
          (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.integrationRec47_zpow_succ_of _ _ hA0, Toolkit.integrationRec47_zpow_succ_of _ _ hB0]
    generalize (env "d" + env "e" * t) ^ k = X
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    simp only [hm, hp] at h2 hW ⊢
    push_cast at hW ⊢
    set u := (((k : 𝕜) + 1) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2))⁻¹ with hu_def
    have hu : ((k : 𝕜) + 1) * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    set v := (2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2))⁻¹ with hv_def
    have hv : (2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) * v = 1 := by rw [hv_def]; exact mul_inv_cancel₀ h2P
    have huv : ((q : 𝕜) + 1) * u + v = 0 := by
      have h0 : (2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) * (((q : 𝕜) + 1) * u + v) = 0 := by
        linear_combination ((env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * u) * h2 - hu + hv
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h h2P
      · exact h
    linear_combination (X * Y) * hu + (X * Y * u * (env "d" + env "e" * t) * (env "b" * env "e" - env "c" * env "d" + env "c" * env "e" * t)) * h2 + (X * Y * (2 * env "c" * env "d" + -1 * env "b" * env "e") * (env "d" + env "e" * t)) * huv

theorem listRule103_nondegenerate_real : listRule103_nondegenerate.Holds .real :=
  rubi1212r103Nondeg_holds Interp.real

theorem listRule103_nondegenerate_complex : listRule103_nondegenerate.Holds .complex :=
  rubi1212r103Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #102** with `4 a c (p + 1) ≠ 0`: `m + 2 p + 3 = 0` and `p < -1`, so `m ≥ 1`. -/
theorem rubi1212r102Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule102_nondegenerate.conditions listRule102_nondegenerate.body listRule102_nondegenerate.result listRule102_nondegenerate.integrals := by
  intro env hc t hF
  have hW : 4 * env "a" * env "c" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [listRule102_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "m" + 2 * env "p" + 3 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [listRule102_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hgp := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule102_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule102_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule102_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((q : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk : (k : 𝕜) + 2 * (q : 𝕜) + 3 = 0 := by rw [← hm, ← hp]; exact hrel
  have hkz : k + 2 * q + 3 = 0 := by exact_mod_cast hk
  have hk1 : 1 ≤ k := by omega
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e3 : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e4 : I.toInt? (env "m" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e5 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule102_nondegenerate.body →
      (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule102_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec57_toInt?_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule102_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e3, e4, e5, hkp1, Toolkit.integrationRec57_toInt?_two]
    first | done | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (intro h'; exact h (by omega)) | omega
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [listRule102_nondegenerate, Defined, eval, recEnv, hkm, hkp1, Toolkit.integrationRec57_toInt?_two, Toolkit.integrationRec57_toInt?_neg_one]
    first | done | exact ⟨⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, by simpa using hW'⟩, by simpa using hW'⟩ |
      exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, by simpa using hW'⟩ |
      (refine ⟨⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, ?_⟩, ?_⟩ <;> simpa using hW')
  · simp only [listRule102_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, e3, e4, e5, hkp1, Toolkit.integrationRec57_toInt?_two]
    have hEF : eval I (Function.update env "x" t) listRule102_nondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [listRule102_nondegenerate, eval, hkm, hkp, Toolkit.integrationRec57_toInt?_two]
    set u := (4 * env "a" * env "c" * (env "p" + 1))⁻¹ with hu_def
    have hU : 4 * env "a" * env "c" * (env "p" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (listRule102_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule102_nondegenerate.result) =
        fun w => -1 * (env "d" + env "e" * w) ^ k * 2 * env "c" * w * (env "a" + env "c" * w ^ 2) ^ (q + 1) * u +
          -1 * env "m" * 2 * env "c" * env "d" * u * Φ "I1" w := by
      funext w
      simp [listRule102_nondegenerate, eval, recEnv, hkm, hkp1, Toolkit.integrationRec57_toInt?_two, Toolkit.integrationRec57_toInt?_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := Or.inl (ht (by omega))
    have hA0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := Or.inl (ht (by omega))
    have hin : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; ring)
    have hlin : HasDerivAt (fun w => env "d" + env "e" * w) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine (((((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlin).const_mul (-1)).mul_const 2).mul_const (env "c")).mul
      (hasDerivAt_id' t)).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).mul_const u |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, id, Pi.mul_apply]
    have hZD : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) := by
      rw [← Toolkit.integrationRec57_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hZD, Toolkit.integrationRec57_zpow_succ_of _ _ hA0]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Z
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    clear_value u
    simp only [hm, hp] at hU ⊢
    push_cast
    linear_combination (Y * Z * (env "d" + env "e" * t)) * hU +
      (-2 * Y * Z * env "c" * u * (env "a" + env "c" * t ^ 2) * (env "d" + env "e" * t)) * hk

theorem listRule102_nondegenerate_real : listRule102_nondegenerate.Holds .real :=
  rubi1212r102Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule102_nondegenerate_complex : listRule102_nondegenerate.Holds .complex :=
  rubi1212r102Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.2 #91 fails over `ℝ` at `c = 0`, `d = 5`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule91_fractional_counterexample_real : ¬listRule91.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    listRule91 h (by simp [listRule91, List.lookup])
    (fun s => if s = "c" then 0 else if s = "d" then 5 else if s = "m" then 1 / 2 else 1)
    (by real_defined [listRule91])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule91, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule91] at hΦ

/-- 1.2.1.2 #92 fails over `ℝ` at `a = 0`, `m = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule92_fractional_counterexample_real : ¬listRule92.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    listRule92 h (by simp [listRule92, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 1 / 2 else 1)
    (by real_defined [listRule92])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule92, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule92] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.1.2 #87: `√(b x + c x²) = √(b x) √(1 + c x / b)` where `c < 0` and the left side is
positive. -/
theorem listRule87_fractional_real : listRule87.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule87.conditions
    listRule87.body listRule87.result
      listRule87.integrals
  intro env hcs t hF
  simp [listRule87, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, S1.section1StatedRewrites_pow_r, S1.section1StatedRewrites_def_r, S1.root_r, S1.rootDef_r] at *
  have hc : c < 0 := hcs.2.2.2.1
  obtain ⟨hD, hR, hS⟩ := hF
  have hQ : ∀ᶠ x in 𝓝 t, 0 < b * x + c * x ^ 2 := hS.mono fun x h => by
    apply Real.sqrt_ne_zero'.1
    rcases h with h | h | h; exacts [h, h.ne', h.1]
  have hP := hQ.mono fun x h => split_q hc h
  refine ⟨⟨hD, ⟨hP.mono fun x h => h.2.1.le, Or.inl hP.self_of_nhds.1,
    hP.mono fun x h => h.2.2.1.le⟩, hP.mono fun x h =>
      Or.inl ⟨Real.sqrt_ne_zero'.2 h.2.1, Real.sqrt_ne_zero'.2 h.2.2.1⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨-, hbx, -, e⟩ := hP.self_of_nhds
  rw [e, Real.sqrt_mul hbx.le]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #93: lowering the exponent of the quadratic when `m + 2 p + 2 = 0`. -/
theorem rubi1212r93_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt 0 (-1 / 2)) :
    AntiderivRecHoldsF I P "x" listRule93.conditions
      listRule93.body
      listRule93.result listRule93.integrals := by
  intro env hcs t hF
  simp [listRule93, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h2, -, hm, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 1 ≠ 0 := fun h => hlt (by
    rwa [show p = -1 / 2 by linear_combination (hm - h) / 2] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).mul
      (hasDerivAt_line (d * b + -(2 * a * e)) (2 * c * d + -(b * e)) t)).const_mul
        (-(2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (p * (b ^ 2 + -(4 * a * c)) * (2 * (m + 1) *
      (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one m hDn, K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)
  generalize (2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem listRule93_fractional_real : listRule93.HoldsF .real :=
  rubi1212r93_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule93_fractional_complex : listRule93.HoldsF .complex :=
  rubi1212r93_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- #94: the case `b = 0` of #93. -/
theorem rubi1212r94_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt 0 (-1 / 2)) :
    AntiderivRecHoldsF I P "x" listRule94.conditions
      listRule94.body
      listRule94.result listRule94.integrals := by
  intro env hcs t hF
  simp [listRule94, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h2, hm, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 1 ≠ 0 := fun h => hlt (by
    rwa [show p = -1 / 2 by linear_combination (hm - h) / 2] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).mul
      (hasDerivAt_line (-(2 * a * e)) (2 * c * d) t)).const_mul
        (-(2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (-(4 * a * c * p * (2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one m hDn, K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)
  generalize (2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem listRule94_fractional_real : listRule94.HoldsF .real :=
  rubi1212r94_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule94_fractional_complex : listRule94.HoldsF .complex :=
  rubi1212r94_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- #95: raising the exponent of the quadratic when `m + 2 p + 2 = 0`. -/
theorem rubi1212r95_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" listRule95.conditions
      listRule95.body
      listRule95.result listRule95.integrals := by
  intro env hcs t hF
  simp [listRule95, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hd, -, -, hm, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).mul
      (hasDerivAt_line (d * b + -(2 * a * e)) (2 * c * d + -(b * e)) t)).const_mul
        (((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-(2 * (2 * p + 3) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_two m hDn, K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := (p + 1) * (b ^ 2 + -(4 * a * c))) (mul_ne_zero hp hd)
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem listRule95_fractional_real : listRule95.HoldsF .real :=
  rubi1212r95_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule95_fractional_complex : listRule95.HoldsF .complex :=
  rubi1212r95_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- #96: the case `b = 0` of #95. -/
theorem rubi1212r96Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule96_nondegenerate.conditions
      listRule96_nondegenerate.body
      listRule96_nondegenerate.result
        listRule96_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule96_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hm, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).mul
      (hasDerivAt_line (a * e) (-(c * d)) t)).const_mul ((2 * a * c * (p + 1))⁻¹)).add
    (hΦ.const_mul ((2 * p + 3) * (c * d ^ 2 + a * e ^ 2) * (2 * a * c * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_two m hDn, K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem listRule96_nondegenerate_fractional_real : listRule96_nondegenerate.HoldsF .real :=
  rubi1212r96Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule96_nondegenerate_fractional_complex : listRule96_nondegenerate.HoldsF .complex
  :=
  rubi1212r96Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #101: raising the exponent of the quadratic when `m + 2 p + 3 = 0`. -/
theorem linQuadPowEqReduce_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" listRule101.conditions
      listRule101.body
      listRule101.result
        listRule101.integrals := by
  intro env hcs t hF
  simp [listRule101, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hd, -, -, hm, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).mul
      (hasDerivAt_line (b) (2 * c) t)).const_mul (((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (m * (2 * c * d + -(b * e)) * ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := (p + 1) * (b ^ 2 + -(4 * a * c))) (mul_ne_zero hp hd)
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem listRule101_fractional_real : listRule101.HoldsF .real :=
  linQuadPowEqReduce_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule101_fractional_complex : listRule101.HoldsF .complex
  :=
  linQuadPowEqReduce_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- #102: the case `b = 0` of #101. -/
theorem rubi1212r102Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule102_nondegenerate.conditions
      listRule102_nondegenerate.body
      listRule102_nondegenerate.result
        listRule102_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule102_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hm, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).mul
      (hasDerivAt_line (0) (2 * c) t)).const_mul (-(4 * a * c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(m * 2 * c * d * (4 * a * c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 4 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) ha) hc) hp)
  generalize (4 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem listRule102_nondegenerate_fractional_real : listRule102_nondegenerate.HoldsF .real :=
  rubi1212r102Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule102_nondegenerate_fractional_complex : listRule102_nondegenerate.HoldsF .complex
  :=
  rubi1212r102Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #103: raising the exponent of the linear factor when `m + 2 p + 3 = 0`. -/
theorem rubi1212r103Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule103_nondegenerate.conditions
      listRule103_nondegenerate.body
      listRule103_nondegenerate.result
        listRule103_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule103_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h2, -, hm, h1, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (e * ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul ((2 * c * d + -(b * e)) * (2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero h1 h2)
  generalize ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero two_ne_zero h2)
  generalize (2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hk1 hDi hQi 
  grind

theorem listRule103_nondegenerate_fractional_real : listRule103_nondegenerate.HoldsF .real :=
  rubi1212r103Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule103_nondegenerate_fractional_complex : listRule103_nondegenerate.HoldsF .complex
  :=
  rubi1212r103Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #77: the case `b = 0` of #76. -/
theorem rubi1212r77Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule77_nondegenerate.conditions
      listRule77_nondegenerate.body listRule77_nondegenerate.result
      listRule77_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule77_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hc, hm⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds
  have hDn := K.ne_zero _ _ hD0
  have hQn := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨⟨hDm2, hQ⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_lin K (m' := m + -1) (-1) hD0 (by simp)).const_mul
    (e * (c * (m + -1))⁻¹)).add (hΦ.const_mul c⁻¹)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_two m hDn]
  have hk0 := mul_inv_cancel₀ (mul_ne_zero hc hm)
  generalize (c * (m + -1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ hc
  generalize c⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hk1 hDi hQi
  grind

theorem listRule77_nondegenerate_fractional_real : listRule77_nondegenerate.HoldsF .real :=
  rubi1212r77Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule77_nondegenerate_fractional_complex :
    listRule77_nondegenerate.HoldsF .complex :=
  rubi1212r77Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #83: raising the exponent of a linear factor over a binomial quadratic. -/
theorem linPowOverQuad_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" listRule83.conditions
      listRule83.body listRule83.result
      listRule83.integrals := by
  intro env hcs t hF
  simp [listRule83, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm : m + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds
  have hDn := K.ne_zero _ _ hD0
  have hQn := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨⟨hD1, hQ⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_lin K (m' := m + 1) 1 hD0 (by simp)).const_mul
    (e * ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (c * (c * d ^ 2 + a * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (mul_ne_zero hm hr)
  generalize ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ hr
  generalize (c * d ^ 2 + a * e ^ 2)⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hk1 hDi hQi
  grind

theorem listRule83_fractional_real : listRule83.HoldsF .real :=
  linPowOverQuad_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule83_fractional_complex : listRule83.HoldsF .complex :=
  linPowOverQuad_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

omit [CharZero 𝕜] in
theorem rubi1212r84_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" listRule84.conditions listRule84.body listRule84.result
      listRule84.integrals := by
  intro env _ t hF
  simp [listRule84, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem listRule84_fractional_real : listRule84.HoldsF .real :=
  rubi1212r84_holdsF Interp.real PowerExt.real

theorem listRule84_fractional_complex : listRule84.HoldsF .complex :=
  rubi1212r84_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
theorem rubi1212r85_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" listRule85.conditions listRule85.body listRule85.result
      listRule85.integrals := by
  intro env _ t hF
  simp [listRule85, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem listRule85_fractional_real : listRule85.HoldsF .real :=
  rubi1212r85_holdsF Interp.real PowerExt.real

theorem listRule85_fractional_complex : listRule85.HoldsF .complex :=
  rubi1212r85_holdsF Interp.complex PowerExt.complex

theorem rubi1212r82_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" listRule82.conditions listRule82.body listRule82.result
      listRule82.integrals := by
  intro env hcs t hF
  simp [listRule82, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hr, -, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm : m + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds
  have hDn := K.ne_zero _ _ hD0
  have hQn := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨⟨hD1, hQ⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_lin K (m' := m + 1) 1 hD0 (by simp)).const_mul
    (e * ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (mul_ne_zero hm hr)
  generalize ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ hr
  generalize (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hk1 hDi hQi
  grind

theorem listRule82_fractional_real : listRule82.HoldsF .real :=
  rubi1212r82_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule82_fractional_complex : listRule82.HoldsF .complex :=
  rubi1212r82_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

end

end OSR.Rubi.S1_2_1_2
