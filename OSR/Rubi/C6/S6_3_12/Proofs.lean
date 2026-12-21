module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.CalculusLogCut
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C6.S6_3_12.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec159
public import OSR.Toolkit.IntegrationRec261
public import OSR.Toolkit.LocalSimp.Lp37AlgebraCosh
public import OSR.Toolkit.Lp37AlgebraCosh
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_3_12

section
attribute [local simp] _root_.OSR.Toolkit.lp37AlgebraCosh_z2 _root_.OSR.Toolkit.lp37AlgebraCosh_m1
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

noncomputable def env (s : String) : ℂ :=
  if s="a" then (Real.pi : ℂ)*Complex.I else if s ∈ ["e","c"] then 1 else 0

theorem value : Toolkit.argument 1 = -((Real.cosh 1 : ℝ):ℂ) := by
  simp [Toolkit.argument,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_3_12_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_6_3_12_r3_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.12 (d+e x)^m tanh(a+b x+c x^2)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .tanh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .tanh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 11899
  description := "RUBI 6.3.12 #3"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.12 (d+e x)^m tanh(a+b x+c x^2)^n:3" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.12 (d+e x)^m tanh(a+b x+c x^2)^n.m#3"

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37AlgebraCosh_z2 _root_.OSR.Toolkit.lp37AlgebraCosh_m1
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- counterexample: At z=1 the log argument cosh(πi+z²) is a negative real, with nonzero complex derivative. The source tanh is defined in a neighbourhood. The explicit principal log term is discontinuous even with a differentiable residual primitive. -/
theorem rule3_nondegenerate_counterexample_complex : ¬ rule3_nondegenerate.Holds .complex := by
  have hn : Toolkit.argument 1 ≠ 0 := by rw [value]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.cosh_pos 1).ne')
  have near : ∀ᶠ z in 𝓝 (1:ℂ), Toolkit.argument z≠0 := (show ContinuousAt Toolkit.argument 1 by unfold Toolkit.argument; fun_prop).eventually_ne hn
  have guards : ∀ g ∈ rule3_nondegenerate.conditions, g.Holds Interp.complex env := by
    norm_num [rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,env]
  have dom : ∀ᶠ z in 𝓝 (1:ℂ), Defined Interp.complex (Function.update env "x" z) rule3_nondegenerate.body := by
    filter_upwards [near] with w hw
    simpa [rule3_nondegenerate,env,Defined,eval,Interp.complex,Toolkit.argument] using hw
  let H := rule3_nondegenerate.integrals[0]!.2
  let slope := eval Interp.complex (Function.update env "x" (1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*slope
  have slopes : ∀ i ∈ rule3_nondegenerate.integrals, HasDerivAt (Φ i.1) (eval Interp.complex (Function.update env "x" (1:ℂ)) i.2) 1 := by
    intro i hi
    simp only [rule3_nondegenerate,List.mem_singleton] at hi
    subst i
    simpa [Φ,slope,H,rule3_nondegenerate] using ((hasDerivAt_id' (1:ℂ)).mul_const slope)
  intro rule
  have hc := (((rule env guards 1 dom).2 Φ slopes).2).continuousAt
  have reduced : ContinuousAt (fun z : ℂ => Complex.log (Toolkit.argument z)*2⁻¹) 1 := by
    simpa [rule3_nondegenerate,env,eval,Interp.complex,recEnv,Toolkit.argument] using hc
  have cont : ContinuousAt (fun z : ℂ => Complex.log (Toolkit.argument z)) 1 := by
    simpa [mul_assoc] using reduced.mul_const (2:ℂ)
  have hs : Complex.sinh ((Real.pi:ℂ)*Complex.I+1) = -((Real.sinh 1 : ℝ):ℂ) := by
    simp [Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  have ds := (Complex.hasStrictDerivAt_cosh _).comp (1:ℂ)
    (((hasStrictDerivAt_id (1:ℂ)).pow 2).const_add ((Real.pi:ℂ)*Complex.I))
  have da : HasStrictDerivAt Toolkit.argument (-((Real.sinh 1:ℝ):ℂ)*2) 1 := by
    unfold Toolkit.argument
    simpa [Function.comp_def,hs] using ds
  have nz : -((Real.sinh 1:ℝ):ℂ)*2≠0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr zero_lt_one).ne')) (by norm_num)
  apply CalculusAudit.log_cut_discontinuous (z:=Toolkit.argument 1) (by rw [value,Complex.neg_re,Complex.ofReal_re]; exact neg_lt_zero.mpr (Real.cosh_pos 1)) (by rw [value,Complex.neg_im,Complex.ofReal_im,neg_zero])
  change Tendsto Complex.log (𝓝 (Toolkit.argument 1)) _
  rw [←da.map_nhds_eq nz]
  exact (Filter.tendsto_map'_iff).2 cont

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at d = 1, e = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1, over ℝ and over ℂ (Lean theorems rubi6312r3_counterexample_real and rubi6312r3_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule3_counterexample_real : ¬ rule3.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule3.conditions rule3.body rule3.result rule3.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "d" ∨ s = "e" then 1 else 0) (1 : ℝ) (by simp [rule3, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg] <;> first | (norm_num [Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec159_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec159_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule3, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg] <;> first | (norm_num [Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec159_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec159_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule3.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "d" ∨ s = "e" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule3, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1, over ℝ and over ℂ (Lean theorems rubi6312r3_counterexample_real and rubi6312r3_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule3.conditions rule3.body rule3.result rule3.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "d" ∨ s = "e" then 1 else 0) (1 : ℂ) (by simp [rule3, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg] <;> first | (norm_num [Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec159_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec159_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule3, Defined, eval, Interp.complex, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg] <;> first | (norm_num [Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec159_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec159_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule3.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "d" ∨ s = "e" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule3, Defined, eval, Interp.complex, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, e = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi6312r4_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule4_counterexample_real : ¬ rule4.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule4.conditions rule4.body rule4.result rule4.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "e" then 1 else 0) (1 : ℝ) (by simp [rule4, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg] <;> first | (norm_num [Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec159_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec159_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule4, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg] <;> first | (norm_num [Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec159_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec159_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule4.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "e" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule4, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem hasDerivAt_quad {𝕜 : Type} [NontriviallyNormedField 𝕜] (a b c t : 𝕜) :
    HasDerivAt (fun w => a + b * w + c * w ^ 2) (b + 2 * c * t) t := by
  have := (Toolkit.integrationRec261_hasDerivAt_lin a b t).add ((hasDerivAt_pow 2 t).const_mul c)
  convert this using 1
  push_cast
  ring

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
    rule3_nondegenerate.result rule3_nondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_nondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.integrationRec261_iv2R] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule3_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R, Real.cosh_pos,
        hc0] at h ⊢
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule3_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule3_nondegenerate.result) = fun w => env "e" *
            Real.log (Real.cosh (env "a" + env "b" * w + env "c" * w ^ 2)) * (2 * env "c")⁻¹ +
            (2 * env "c" * env "d" - env "b" * env "e") * (2 * env "c")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule3_nondegenerate, eval, recEnv, Interp.real, Toolkit.integrationRec261_ivm1R, Toolkit.integrationRec261_iv2R, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := ((Real.hasDerivAt_cosh _).comp t (hasDerivAt_quad (env "a") (env "b") (env "c")
      t)).log (Real.cosh_pos _).ne'
    have hch := (Real.cosh_pos (env "a" + env "b" * t + env "c" * t ^ 2)).ne'
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule3_nondegenerate, eval, Interp.real, Toolkit.integrationRec261_iv2R, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    simp only [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring

end

end OSR.Rubi.S6_3_12
