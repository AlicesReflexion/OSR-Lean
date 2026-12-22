module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_3_12.Stated
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_12

section
attribute [local simp] _root_.OSR.Toolkit.sin3_2 _root_.OSR.Toolkit.sin3_1 _root_.OSR.Toolkit.sin2_1 _root_.OSR.Toolkit.sin1_2 _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.logThree _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.cos3_2 _root_.OSR.Toolkit.cos3_1 _root_.OSR.Toolkit.cos2_1 _root_.OSR.Toolkit.cos1_2 _root_.OSR.Toolkit.cos1_1 _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.S4_3_9.nearNonzero; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

noncomputable def env_rubi_4_3_12_r4 : String → ℂ := (fun s => if s = "a" ∨ s = "e" then 1 else 0)

/-- complex: counterexample at x=1 with a=1, e=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_3_12_r4_refuted_complex). -/
theorem rule4_counterexample_complex : ¬ rule4.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_3_12_r4 (1)
  · cnorm rule4 env_rubi_4_3_12_r4
  · source_complex_near rule4 env_rubi_4_3_12_r4
  · cnorm rule4 env_rubi_4_3_12_r4

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def rule6_sourceNondegenerate : CRule := { rule6_source with
  id := "integration.source_4_3_12_r6_nondegenerate"
  conditions := rule6_source.conditions ++ [.eq (.var "e") (.int 0)] }

theorem rule6_sourceNondegenerate_complex : rule6_sourceNondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule6_sourceNondegenerate.conditions rule6_sourceNondegenerate.body rule6_sourceNondegenerate.result rule6_sourceNondegenerate.integrals
  intro env guards t source
  have he := guards _ (show rule6_sourceNondegenerate.conditions[1]! ∈ rule6_sourceNondegenerate.conditions by simp [rule6_sourceNondegenerate,rule6_source])
  norm_num [rule6_sourceNondegenerate,rule6_source,Cond.Holds,Defined,eval,Interp.complex] at he
  have g := guards _ (show rule6_sourceNondegenerate.conditions[0]! ∈ rule6_sourceNondegenerate.conditions by simp [rule6_sourceNondegenerate,rule6_source])
  norm_num [rule6_sourceNondegenerate,rule6_source,Cond.Holds,Defined,eval,Interp.complex,he] at g
  have hc : env "c" ≠ 0 := by intro h; simp [h] at g
  have coef : 2*env "c"*env "d"*((env "c")⁻¹*(1/2)) = env "d" := by field_simp [hc]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule6_sourceNondegenerate,rule6_source,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    simpa [rule6_sourceNondegenerate,rule6_source,Defined,eval,Interp.complex] using hv
  · filter_upwards [source] with v hv
    norm_num [rule6_sourceNondegenerate,rule6_source,Defined,eval,Interp.complex] at hv
    norm_num [rule6_sourceNondegenerate,rule6_source,Defined,eval,Interp.complex,recEnv,hc,hv]
  · have h := slopes _ (show rule6_sourceNondegenerate.integrals[0]! ∈ rule6_sourceNondegenerate.integrals by simp [rule6_sourceNondegenerate,rule6_source])
    norm_num [rule6_sourceNondegenerate,rule6_source,eval,Interp.complex] at h
    norm_num [rule6_sourceNondegenerate,rule6_source,eval,Interp.complex,recEnv,he,coef]
    exact h.const_mul _

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def cot (s : String) : ℂ := if s = "b" ∨ s = "e" then 1 else 0

/-- counterexample: over ℝ, at x=0 with a=-1, b=0, c=1, d=-1, e=0, other parameters 0. The source conditions hold and the integrand is defined near x=0. The result is undefined (Lean theorem OSR.SourceChecks.rubi_4_3_12_r6_refuted_real). counterexample: The cotangent source is defined near π/2 and the result divides by c=0. -/
theorem rule6_source_counterexample_complex : ¬ rule6_source.Holds .complex := by
  apply SourceComplex.badRec rule6_source rfl cot (Real.pi/2 : ℂ)
  · intro j hj
    simp only [rule6_source, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · norm_num [rule6_source, cot, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq]
  · have near := (Complex.continuous_sin.continuousAt (x := (Real.pi/2:ℂ))).eventually_ne (by rw [Complex.sin_pi_div_two]; norm_num : Complex.sin (Real.pi/2:ℂ) ≠ 0)
    filter_upwards [near] with w hw
    norm_num [rule6_source, cot, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq, hw]
  · intro Φ
    norm_num [rule6_source, cot, Cond.Holds, Defined, eval, Interp.complex, Complex.I_sq, recEnv]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def ρ (s : String) : ℝ :=
  if s="a" then -(Real.pi/2) else if s="c" ∨ s="d" then 1 else 0

/-- At x=0, the phase is -π/2. Its sine stays nonzero nearby, but its
real logarithm has no value there, even though its coefficient is zero. -/
theorem rule6_sourceNondegenerate_counterexample_real : ¬ rule6_sourceNondegenerate.Holds .real := by
  apply not_antiderivRecHolds_result (I := Interp.real) (x := "x")
    (cs := rule6_sourceNondegenerate.conditions) (F := rule6_sourceNondegenerate.body)
    (G := rule6_sourceNondegenerate.result) (ints := rule6_sourceNondegenerate.integrals) ρ 0
    (Φ := fun _ _ => 0)
  · norm_num [rule6_sourceNondegenerate,rule6_source,ρ, Cond.Holds,Defined,eval,Interp.real]
  · have h : ContinuousAt (fun z : ℝ => Real.sin (-(Real.pi/2) + z^2)) 0 := by fun_prop
    filter_upwards [h.eventually_ne (by simp : Real.sin (-(Real.pi/2) + (0:ℝ)^2) ≠ 0)] with z hz
    simpa [rule6_sourceNondegenerate,rule6_source,ρ,Defined,eval,Interp.real] using hz
  · intro j hj
    simp only [rule6_sourceNondegenerate,rule6_source,List.mem_singleton] at hj
    subst j
    simpa [rule6_sourceNondegenerate,rule6_source,ρ,eval,Interp.real, Real.cot_eq_cos_div_sin] using
      (hasDerivAt_const (0:ℝ) (0:ℝ))
  · norm_num [rule6_sourceNondegenerate,rule6_source,ρ,recEnv,Defined,eval,Interp.real]

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.sqrt_sin_one_ne _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos _root_.OSR.Toolkit.sqrt_cot_ne
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

noncomputable def env_rubi_4_3_12_r6 (s : String) : ℝ := if s = "a" then -1 else if s = "c" then 1 else if s = "d" then -1 else 0

/-- counterexample: over ℝ, at x=0 with a=-1, b=0, c=1, d=-1, e=0, other parameters 0. The source conditions hold and the integrand is defined near x=0. The result is undefined (Lean theorem OSR.SourceChecks.rubi_4_3_12_r6_refuted_real). -/
theorem rule6_source_counterexample_real : ¬ rule6_source.Holds .real := by
  apply Toolkit.badRec rule6_source rfl env_rubi_4_3_12_r6 0
  · intro i hi
    simp only [rule6_source, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm rule6_source env_rubi_4_3_12_r6
  · filter_upwards [Ioo_mem_nhds (show (0 : ℝ)-1/8 < 0 by norm_num) (show (0 : ℝ) < 0+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    have negSin : Real.sin (-1 + w^2) ≠ 0 := by
      have small : w^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]
      have pos := Real.sin_pos_of_pos_of_lt_pi (show 0 < 1-w^2 by linarith) (show 1-w^2 < Real.pi by nlinarith [Real.pi_gt_three, sq_nonneg w])
      rw [show -1+w^2 = -(1-w^2) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr pos.ne'
    on_source rule6_source env_rubi_4_3_12_r6
  · intro Φ
    source_norm rule6_source env_rubi_4_3_12_r6
    exact Toolkit.real_sin_one_pos.le

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, e = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi4312r4_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule4_counterexample_real : ¬ rule4.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule4.conditions rule4.body rule4.result
  refine not_antiderivHoldsUnder (fun s => if s = "a" ∨ s = "e" then 1 else 0) (1 : ℝ) (by simp [rule4, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | (norm_num [Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule4, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | (norm_num [Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) ?_
  intro h
  simp [rule4, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at d = 1, e = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4312r3_counterexample_real and rubi4312r3_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule3_counterexample_real : ¬ rule3.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule3.conditions rule3.body rule3.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" then 1 else 0) (1 : ℝ) (by simp [rule3, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num [Toolkit.intValue_two, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule3, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num [Toolkit.intValue_two, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ?_
  intro h
  simp [rule3, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi4312r3_counterexample_real and rubi4312r3_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule3.conditions rule3.body rule3.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" then 1 else 0) (1 : ℂ) (by simp [rule3, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num [Toolkit.intValue_two, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule3, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num [Toolkit.intValue_two, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ?_
  intro h
  simp [rule3, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Counterexample** to `rule5`: at b = e = 1 and the other metavariables 0 the condition 2 c d - b e ≠ 0 holds and the integrand is defined near x = 0, but (2 c)^(-1) is not. -/
theorem linTanTrinom_not (I : Interp 𝕜) (hnear : ∀ᶠ w in 𝓝 (0 : 𝕜), I.tanDefined w) :
    ¬ AntiderivRecHolds I "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "e" then 1 else 0) 0 (by simp [rule5, Cond.Holds, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_neg_one]) (by filter_upwards [hnear] with w hw; simpa [rule5, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_neg_one] using hw)
    (fun _ w => w * eval I (Function.update (fun s => if s = "b" ∨ s = "e" then 1 else 0) "x" 0) (rule5.integrals.head!.2)) ?_ ?_
  · simp only [rule5, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact hasDerivAt_mul_const _
  · intro h
    simp only [rule5, Defined, eval, Interp.toInt?_cast] at h
    simp [recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h

/-- counterexample: at b = e = 1 and the other metavariables 0 the condition 2 c d - b e ≠ 0 holds and the integrand is defined near x = 0, but (2 c)^(-1) is not (Lean theorems linTanTrinom_counterexample_real and linTanTrinom_counterexample_complex). The rule needs c ≠ 0, which this migration does not add. -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real :=
  linTanTrinom_not Interp.real (by simpa [Interp.real] using Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos 0 ≠ 0))

/-- counterexample: at b = e = 1 and the other metavariables 0 the condition 2 c d - b e ≠ 0 holds and the integrand is defined near x = 0, but (2 c)^(-1) is not (Lean theorems linTanTrinom_counterexample_real and linTanTrinom_counterexample_complex). The rule needs c ≠ 0, which this migration does not add. -/
theorem rule5_counterexample_complex : ¬ rule5.Holds .complex :=
  linTanTrinom_not Interp.complex (by simpa [Interp.complex] using Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos 0 ≠ 0))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.12 #1: rewriting as the same integral. -/
theorem rubi4312r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env _ t hF
  simp [rule1, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi4312r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi4312r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.12 #2: rewriting as the same integral. -/
theorem rubi4312r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env _ t hF
  simp [rule2, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi4312r2_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi4312r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.12 #7: rewriting as the same integral. -/
theorem rubi4312r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule9_fractional_real : rule9.HoldsF .real :=
  rubi4312r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  rubi4312r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule10_fractional_real : rule10.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S4_3_12
