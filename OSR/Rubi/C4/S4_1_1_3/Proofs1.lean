module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.C4.S4_1_2_2.Proofs1
public import OSR.Rubi.C4.S4_1_2_2.Proofs3
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_3_11.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.RealTrigRule
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_3

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S6_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule18_real : rule18.Holds .real := by
  apply Toolkit.replace_one_residual
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  have ht : Real.tan (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rule18, Defined, eval, Interp.real] at h
    tauto
  have hn : Real.sin (env "e" + env "f" * env "x") ≠ 0 := by
    contrapose! ht
    simp [Real.tan_eq_sin_div_cos, ht]
  have hc : Real.cos (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rule18, Defined, eval, Interp.real] at h
    tauto
  have ex : ((Real.tan (env "e" + env "f" * env "x"))^2)⁻¹ = (1 + -(Real.sin (env "e" + env "f" * env "x"))^2) * ((Real.sin (env "e" + env "f" * env "x"))^2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc,hn]
    linear_combination circle
  norm_num [rule18, Defined, eval, Interp.real, hn, ht, hc] at h ⊢
  exact ⟨h, by rw [mul_assoc, ← ex]⟩

theorem rule18_complex : rule18.Holds .complex := by
  apply Toolkit.replace_one_residual
  intro env h
  have circle := Complex.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  have ht : Complex.tan (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rule18, Defined, eval, Interp.complex] at h
    tauto
  have hn : Complex.sin (env "e" + env "f" * env "x") ≠ 0 := by
    contrapose! ht
    simp [Complex.tan_eq_sin_div_cos, ht]
  have hc : Complex.cos (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rule18, Defined, eval, Interp.complex] at h
    tauto
  have ex : ((Complex.tan (env "e" + env "f" * env "x"))^2)⁻¹ = (1 + -(Complex.sin (env "e" + env "f" * env "x"))^2) * ((Complex.sin (env "e" + env "f" * env "x"))^2)⁻¹ := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hc,hn]
    linear_combination circle
  norm_num [rule18, Defined, eval, Interp.complex, hn, ht, hc] at h ⊢
  exact ⟨h, by rw [mul_assoc, ← ex]⟩

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rule24_nondegenerate : CRule := { rule24 with
  id := rule24.id ++ "_nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.int (-1)) (.var "p"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem r4113c24_algebra (a b g s c w : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) :
  (w*((a+(b*s)))⁻¹) =
  ((((1*(a)⁻¹)*(w*((c^2))⁻¹))+((-1)*((b*(((a^2)*g))⁻¹)*((w*(g*(s/c)))*(c)⁻¹))))+((-1)*((((a^2)+((-1)*(b^2)))*(((a^2)*(g^2)))⁻¹)*((w*(g*(s/c))^2)*((a+(b*s)))⁻¹)))) := by
  generalize hL : a+b*s = L at hl ⊢
  field_simp [ha,hc,hg,hl]
  subst L
  ring_nf
  simp [circle]
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real := by
  apply S4_1.triple rule24.body (rule24.integrals[0]!).2 (rule24.integrals[1]!).2 (rule24.integrals[2]!).2 (S4_1.coeffs3 rule24.result).1 (S4_1.coeffs3 rule24.result).2.1 (S4_1.coeffs3 rule24.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show rule24.conditions[0]! ∈ rule24_nondegenerate.conditions by simp [rule24, rule24_nondegenerate])
  norm_num [rule24,Cond.Holds,Defined,eval,Interp.real] at guardD
  have repair := guards _ (show rule24_nondegenerate.conditions.getLast! ∈ rule24_nondegenerate.conditions by simp [rule24, rule24_nondegenerate])
  norm_num [rule24, rule24_nondegenerate,Cond.Holds,Defined,eval,Interp.real] at repair
  norm_num [rule24, rule24_nondegenerate, S4_1.coeffs3,S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨hc,p,hp,pd⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hpbound := guards _ (show rule24.conditions[2]! ∈ rule24_nondegenerate.conditions by simp [rule24, rule24_nondegenerate])
  norm_num [rule24,Cond.Holds,Defined,eval,Interp.real,hpVal] at hpbound
  have jp : p < -1 := by exact_mod_cast hpbound
  have gp := pd (by omega)
  have hpShift1 : intValue? (env "p" + (1:ℝ)) = some (p+(1)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep1 := Toolkit.real_zpow_add_natCast_of_defined (env "g" * (Real.tan (env "e" + env "f" * t))) p 1 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have hpShift2 : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 := Toolkit.real_zpow_add_natCast_of_defined (env "g" * (Real.tan (env "e" + env "f" * t))) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have identity := r4113c24_algebra (env "a") (env "b") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.tan (env "e" + env "f" * t)))^p) repair hc gp.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)])
  rw [←Real.tan_eq_sin_div_cos] at identity
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep1 pStep2
  norm_num [rule24, rule24_nondegenerate, S4_1.coeffs3,S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow,hp,hpShift1,hpShift2]
  and_intros <;> first | (solve | simpa only [pStep1,pStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4113c24Nondeg_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero rule24_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rule24, rule24_nondegenerate, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem r4122c2Nondeg_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero S4_1_2_2.rule2_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -1 else if s = "n" then 0 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [S4_1_2_2.rule2, S4_1_2_2.rule2_nondegenerate, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem r4122c68Nondeg_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero S4_1_2_2.rule68_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then -2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [S4_1_2_2.rule68, S4_1_2_2.rule68_nondegenerate, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem r4122c72_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero S4_1_2_2.rule72 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else if s = "n" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [S4_1_2_2.rule72, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem r4311c1_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero S4_3_11.rule1 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [S4_3_11.rule1, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]

theorem r4311c2_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero S4_3_11.rule2 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [S4_3_11.rule2, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]

theorem r4511c1_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero S4_5_11.rule1 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [S4_5_11.rule1, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem r4511c2_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero S4_5_11.rule2 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [S4_5_11.rule2, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- Real parameters that exclude the extra sine pole on the original domain. -/
def rule23_nondegenerate : CRule := { rule23 with
  id := rule23.id ++ "_nondegenerate",conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1))] ++
    [.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0)),
     .or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))] }

theorem r4113c23Nondeg_real_applies : ∃ env t, Toolkit.lp51ElementaryKernel_AdmitsNonzero Interp.real rule23_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "p" then 2 else if s = "b" then 0 else 1
  have hc : Real.cos (Real.pi/4)≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rule23_nondegenerate,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · filter_upwards with z
    norm_num [rule23_nondegenerate,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · norm_num [rule23_nondegenerate,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]

theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hp : intValue? (env "p") with _ | p
  · have H := source.self_of_nhds
    simp [rule23_nondegenerate,rule23,Defined,eval,Interp.real,hp] at H
  have ep := (intValue?_eq _ _).1 hp
  have i1 : intValue? (env "p" + -1) = some (p+(-1)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have i2 : intValue? (env "p" + -2) = some (p+(-2)) := (intValue?_eq _ _).2 (by rw [ep];push_cast;ring)
  have delta := gs _ (show rule23_nondegenerate.conditions[0]! ∈ rule23_nondegenerate.conditions by simp [rule23_nondegenerate,rule23])
  norm_num [rule23_nondegenerate,rule23,Cond.Holds,Defined,eval,Interp.real] at delta
  have gt := gs _ (show rule23_nondegenerate.conditions[2]! ∈ rule23_nondegenerate.conditions by simp [rule23_nondegenerate,rule23])
  norm_num [rule23_nondegenerate,rule23,Cond.Holds,Defined,eval,Interp.real] at gt
  have g0 := gs _ (show rule23_nondegenerate.conditions[3]! ∈ rule23_nondegenerate.conditions by simp [rule23_nondegenerate,rule23])
  norm_num [rule23_nondegenerate,rule23,Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show rule23_nondegenerate.conditions[4]! ∈ rule23_nondegenerate.conditions by simp [rule23_nondegenerate,rule23])
  norm_num [rule23_nondegenerate,rule23,Cond.Holds,Defined,eval,Interp.real] at g1

  have bound : 1<p := by rw [ep] at gt;exact_mod_cast gt
  have pc (z:ℝ) (src:Defined Interp.real (Function.update env "x" z) rule23.body) :
      Real.sin (env "e"+env "f"*z)≠0 := by
    norm_num [rule23,Defined,eval,Interp.real,hp] at src
    rcases g0 with za | zf
    · intro h
      simp [za,h] at src
    · rcases g1 with za | hs
      · intro h
        simp [za,h] at src
      · simpa [zf] using hs
  have domain := source.self_of_nhds
  have hs := pc t domain
  norm_num [rule23_nondegenerate,rule23,Defined,eval,Interp.real,hp] at domain
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule23_nondegenerate,rule23,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl <;> filter_upwards [source] with z hz <;> have si := pc z hz <;>
      norm_num [rule23_nondegenerate,rule23,Defined,eval,Interp.real,hp,i1,i2,si] at hz ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule23_nondegenerate,rule23,Defined,eval,Interp.real,recEnv,delta]
  · have d1 := slopes _ (show rule23.integrals[0]! ∈ rule23_nondegenerate.integrals by simp [rule23_nondegenerate,rule23])
    have d2 := slopes _ (show rule23.integrals[1]! ∈ rule23_nondegenerate.integrals by simp [rule23_nondegenerate,rule23])
    have d3 := slopes _ (show rule23.integrals[2]! ∈ rule23_nondegenerate.integrals by simp [rule23_nondegenerate,rule23])

    norm_num [rule23_nondegenerate,rule23,eval,Interp.real,recEnv,hp,i1,i2,-mul_inv_rev] at d1 d2 d3 ⊢
    let V := env "a"^2 + -(env "b"^2)
    let S := Real.sin (env "e"+env "f"*t)
    let C := Real.cos (env "e"+env "f"*t)
    let Y := env "g"*Real.tan (env "e"+env "f"*t)
    have h1 : Y ^ (p+(-1))=Y^(p+(-2))*Y := by
      exact (congrArg (fun k:ℤ=>Y^k) (show p+(-1)=(p+(-2))+1 by omega)).trans (OSR.Lp41ShiftedPower.next Y _ (by omega))
    have h2 : Y^p=Y^(p+(-1))*Y := by
      exact (congrArg (fun k:ℤ=>Y^k) (show p=(p+(-1))+1 by omega)).trans (OSR.Lp41ShiftedPower.next Y _ (by omega))
    have D := ((d1.const_mul (env "a"*V⁻¹)).sub (d2.const_mul (env "b"*env "g"*V⁻¹))).sub (d3.const_mul (env "a"^2*env "g"^2*V⁻¹))
    convert D using 1
    · dsimp [Y] at h1 h2
      rw [h2,h1]
      dsimp [V]
      rw [Real.tan_eq_sin_div_cos]
      have h := Toolkit.residual_sum (env "a") (env "b") (env "g") S C ((env "g"*(S/C))^(p+(-2))) (by simpa [sub_eq_add_neg] using delta)
        hs (by dsimp [C];tauto) (by dsimp [S];tauto) (Real.sin_sq_add_cos_sq _)
      simpa only [S,C,sub_eq_add_neg] using h.symm

/-- Real native powers on the positive chart, including the fractional cases
1<p<2 that are excluded by the current interpreter. -/
theorem r4113c23_real_native_at (a b g p z t:ℝ) (P Q R:ℝ → ℝ)
    (delta:a^2-b^2≠0) (hs:Real.sin z≠0) (hc:Real.cos z≠0)
    (hv:a+b*Real.sin z≠0) (base:0<g*Real.tan z)
    (one:HasDerivAt P ((g*Real.tan z)^p*(Real.sin z^2)⁻¹) t)
    (two:HasDerivAt Q ((g*Real.tan z)^(p-1)*(Real.cos z)⁻¹) t)
    (three:HasDerivAt R ((g*Real.tan z)^(p-2)*(a+b*Real.sin z)⁻¹) t) :
    HasDerivAt (fun x=>a*(a^2-b^2)⁻¹*P x-b*g*(a^2-b^2)⁻¹*Q x-a^2*g^2*(a^2-b^2)⁻¹*R x)
      ((g*Real.tan z)^p*(a+b*Real.sin z)⁻¹) t := by
  let X := g*Real.tan z
  have p1 : X^(p-1)=X^(p-2)*X := by
    conv_lhs => rw [show p-1=(p-2)+1 by ring,Real.rpow_add base,Real.rpow_one]
  have p2 : X^p=X^(p-1)*X := by
    conv_lhs => rw [show p=(p-1)+1 by ring,Real.rpow_add base,Real.rpow_one]
  apply (((one.const_mul _).sub (two.const_mul _)).sub (three.const_mul _)).congr_deriv
  dsimp [X] at p1 p2
  rw [p2,p1,Real.tan_eq_sin_div_cos]
  exact Toolkit.residual_sum a b g (Real.sin z) (Real.cos z) _ delta hs hc hv (Real.sin_sq_add_cos_sq _)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_1_3_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_4_1_1_3_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "g")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "e", "f", "g", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.var "g")) (.int 0)]
  priority := 12898
  description := "RUBI 4.1.1.3 #1"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:1" "4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m#1"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  refine antiderivRec_lin2 Calc.real rule1_nondegenerate.body (rule1_nondegenerate.integrals[0]!).2 (rule1_nondegenerate.integrals[1]!).2 (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "g")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Interp.real, Defined, eval, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have idx0 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)

  have guard0 := hcs (rule1_nondegenerate.conditions[0]!) (by simp [rule1_nondegenerate])
  norm_num [rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard0
  have guard1 := hcs (rule1_nondegenerate.conditions[1]!) (by simp [rule1_nondegenerate])
  norm_num [rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard1
  have guard2 := hcs (rule1_nondegenerate.conditions[2]!) (by simp [rule1_nondegenerate])
  norm_num [rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard2
  have intGuard1 : (p : ℤ) ≠ -1 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rule1_nondegenerate, Defined, eval, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at h0
  repeat' casesm* _ ∧ _
  have a_nonzero : env "a" ≠ 0 := by
    intro ha
    rw [ha] at guard0
    simp at guard0
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule1_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "g" * (Real.tan (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ p := by nextDom
  have power0_1 : (env "g" * (Real.tan (env "e" + (env "f" * t))))^(p + (1)) = (env "g" * (Real.tan (env "e" + (env "f" * t))))^p * (env "g" * (Real.tan (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.tan (env "e" + (env "f" * t))))^exponent)
      (show (p + (1)) = p+(1:ℕ) by omega)).trans (TrigPower.shift (env "g" * (Real.tan (env "e" + (env "f" * t)))) p 1 dom0)
  try simp only [power0_1]
  generalize (env "g" * (Real.tan (env "e" + (env "f" * t))))^p = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos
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

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def amplitude : Cond := .or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))

def rule3_nondegenerate : CRule :=
  { rule3 with
    id := rule3.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .eq (.var "p") (.app2 .mul (.int 2) (.var "m"))] ++ [amplitude] }

theorem powerId {K : Type} [Field K] (a b S C : K) (k : ℤ)
    (h : a^2-b^2=0) (circle : S^2+C^2=1) (ha : a ≠ 0) (hc : C ≠ 0) :
    a + -(b*S) ≠ 0 ∧
     (S/C)^(2*k) * (a+b*S)^k = a^(2*k) * (S^(2*k) * ((a+ -(b*S))^k)⁻¹) := by
  have prod : (a+b*S)*(a+ -(b*S)) = a^2*C^2 := by grobner
  have nz : a+ -(b*S) ≠ 0 := by intro hz; rw [hz,mul_zero] at prod; exact (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc)) prod.symm
  refine ⟨nz,?_⟩
  have base : (S/C)^2*(a+b*S) = a^2*(S^2*(a+ -(b*S))⁻¹) := by
    generalize hq : a + -(b*S) = Q at nz prod ⊢
    field_simp [hc,nz]
    grobner
  have eq := congrArg (fun y : K => y^k) base
  simpa only [zpow_mul, zpow_ofNat, mul_zpow, inv_zpow] using eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := by
  apply SymDeriv.antiderivRec_lin1_def rule3.body (rule3.integrals[0]!).2 (.pow (.var "a") (.var "p")) (by decide)
  intro env guards t source
  have g0 := guards _ (show rule3.conditions[0]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate,rule3])
  have g1 := guards _ (show rule3.conditions[1]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate,rule3])
  have gp := guards _ (show rule3.conditions[3]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate,rule3])
  have ga := guards amplitude (by simp [rule3_nondegenerate])
  normalise [rule3_nondegenerate,rule3,amplitude, Cond.Holds, Defined, eval, Interp.complex] at g0 g1 gp ga
  obtain ⟨k,hk⟩ := g1
  have cast := (intValue?_eq _ _).mp hk
  have ip : intValue? (env "p") = some (2*k) := (intValue?_eq _ _).2 (by rw [gp,cast]; push_cast; ring)
  have ga' : env "a" ≠ 0 ∨ k = 0 := ga.imp_right (fun hz => by rw [hz] at cast; exact_mod_cast cast.symm)
  refine ⟨?_,?_,?_⟩
  · normalise [rule3_nondegenerate,rule3,amplitude, Cond.Holds, Defined, eval, Interp.complex,ip]
    rcases ga' with ha | rfl
    · exact fun _ => ha
    · simp
  · filter_upwards [source] with z hz
    normalise [rule3_nondegenerate,rule3,amplitude, Cond.Holds, Defined, eval, Interp.complex,ip,hk,Complex.tan_eq_sin_div_cos] at hz ⊢
    rcases ga' with ha | rfl
    · have h := powerId (env "a") (env "b") _ _ k (by linear_combination g0) (Complex.sin_sq_add_cos_sq _) ha hz.1.1
      have hnz := zpow_ne_zero k h.1
      grind
    · simp
  · have hx := source.self_of_nhds
    normalise [rule3_nondegenerate,rule3,amplitude, Cond.Holds, Defined, eval, Interp.complex,ip,hk,Complex.tan_eq_sin_div_cos] at hx ⊢
    rcases ga' with ha | rfl
    · exact (powerId (env "a") (env "b") _ _ k (by linear_combination g0) (Complex.sin_sq_add_cos_sq _) ha hx.1.1).2
    · simp

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  apply SymDeriv.antiderivRec_lin1_def rule3.body (rule3.integrals[0]!).2 (.pow (.var "a") (.var "p")) (by decide)
  intro env guards t source
  have g0 := guards _ (show rule3.conditions[0]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate,rule3])
  have g1 := guards _ (show rule3.conditions[1]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate,rule3])
  have gp := guards _ (show rule3.conditions[3]! ∈ rule3_nondegenerate.conditions by simp [rule3_nondegenerate,rule3])
  have ga := guards amplitude (by simp [rule3_nondegenerate])
  normalise [rule3_nondegenerate,rule3,amplitude, Cond.Holds, Defined, eval, Interp.real] at g0 g1 gp ga
  obtain ⟨k,hk⟩ := g1
  have cast := (intValue?_eq _ _).mp hk
  have ip : intValue? (env "p") = some (2*k) := (intValue?_eq _ _).2 (by rw [gp,cast]; push_cast; ring)
  have ga' : env "a" ≠ 0 ∨ k = 0 := ga.imp_right (fun hz => by rw [hz] at cast; exact_mod_cast cast.symm)
  refine ⟨?_,?_,?_⟩
  · normalise [rule3_nondegenerate,rule3,amplitude, Cond.Holds, Defined, eval, Interp.real,ip]
    rcases ga' with ha | rfl
    · exact fun _ => ha
    · simp
  · filter_upwards [source] with z hz
    normalise [rule3_nondegenerate,rule3,amplitude, Cond.Holds, Defined, eval, Interp.real,ip,hk,Real.tan_eq_sin_div_cos] at hz ⊢
    rcases ga' with ha | rfl
    · have h := powerId (env "a") (env "b") _ _ k (by linear_combination g0) (Real.sin_sq_add_cos_sq _) ha hz.1.1
      have hnz := zpow_ne_zero k h.1
      grind
    · simp
  · have hx := source.self_of_nhds
    normalise [rule3_nondegenerate,rule3,amplitude, Cond.Holds, Defined, eval, Interp.real,ip,hk,Real.tan_eq_sin_div_cos] at hx ⊢
    rcases ga' with ha | rfl
    · exact (powerId (env "a") (env "b") _ _ k (by linear_combination g0) (Real.sin_sq_add_cos_sq _) ha hx.1.1).2
    · simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.1.3 #5: rewriting as the same integral. -/
theorem rubi4113r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi4113r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi4113r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.1.3 #17: rewriting as the same integral. -/
theorem rubi4113r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rubi4113r17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rubi4113r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_0_1.rule2
  _root_.OSR.Rubi.S4_1_1_3.rule1_listRule1
  _root_.OSR.Rubi.S4_1_1_2.rule33
  _root_.OSR.Rubi.S4_1_0_2.rule17
  _root_.OSR.Rubi.S4_1_1_2.rule3_x
  _root_.OSR.Rubi.S4_1_1_2.rule25
  _root_.OSR.Rubi.S4_1_1_2.rule26
  _root_.OSR.Rubi.S4_1_1_3.rule24
  _root_.OSR.Rubi.S4_1_0_1.rule10
  _root_.OSR.Rubi.S4_1_0_1.rule7
  _root_.OSR.Rubi.S4_1_0_1.rule8
  _root_.OSR.Rubi.S4_1_0_1.rule9
  _root_.OSR.Rubi.S4_1_1_1.rule19
  _root_.OSR.Rubi.S4_1_1_1.rule26
  _root_.OSR.Rubi.S4_1_1_1.rule3
  _root_.OSR.Rubi.S4_1_1_1.rule4
  _root_.OSR.Rubi.S4_1_0_2.rule11
  _root_.OSR.Rubi.S4_1_0_2.rule20
  _root_.OSR.Rubi.S4_1_0_2.rule21
  _root_.OSR.Rubi.S4_1_0_2.rule22
  _root_.OSR.Rubi.S4_1_0_2.rule23
  _root_.OSR.Rubi.S4_1_0_2.rule24
  _root_.OSR.Rubi.S4_1_0_2.rule25
  _root_.OSR.Rubi.S4_1_1_1.rule34
  _root_.OSR.Rubi.S4_1_0_3.rule10
  _root_.OSR.Rubi.S4_1_0_3.rule7
  _root_.OSR.Rubi.S4_1_0_3.rule8
  _root_.OSR.Rubi.S4_1_0_3.rule9
  _root_.OSR.Rubi.S4_1_0_1.rule5
  _root_.OSR.Rubi.S4_1_0_1.rule6
  _root_.OSR.Rubi.S4_1_0_3.rule14
  _root_.OSR.Rubi.S4_1_1_3.rule23
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.3 #1: splitting into two integrals. -/
theorem rubi4113r1xNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body
      rule1_nondegenerate.result rule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hb9 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (e + f * x) := hb2.mono fun x h =>
    tri.2.2.2.1 _ fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz3
    clear hn1 hn2 hn3 hg1 hb20 hb30 hb2c tri hc0 hs0
    grind
  · field_simp
    subst hz3
    clear hn1 hn2 hn3 hg1 hb20 hb30 hb2c tri hc0 hs0
    grind

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi4113r1xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi4113r1xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients

/-- 4.1.1.3 #9: splitting into two integrals. -/
theorem r4113c9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body
      rule9.result rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hE : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) ^ 4 = 0 ∨
      P.powDefined (I.cos (e + f * x) ^ 4) (-1) :=
    hb1.mono fun x h => Or.inl (pow_ne_zero 4 (tri.2.2.2.2 _ h))
  have hc0 := tri.2.2.2.2 _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (h1.add (h2.neg)).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  field_simp
  subst hz2
  clear hb20 tri
  grind

theorem rule9_fractional_real : rule9.HoldsF .real :=
  r4113c9_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  r4113c9_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- 4.1.1.3 #12: splitting into two integrals. -/
theorem r4113c12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body
      rule12.result rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 3 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 3)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_of_closed_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  have hE2 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_of_closed_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 hl1 tri hc0 hs0
    grind
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 hl1 tri hc0 hs0
    grind

theorem rule12_fractional_real : rule12.HoldsF .real :=
  r4113c12_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  r4113c12_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.1.3 #18: rewriting as another integral. -/
theorem r4113c18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body
      rule18.result rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hE1 : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 2) (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_of_closed_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hb10 hb30 tri hc0 hs0
  grind

theorem rule18_fractional_real : rule18.HoldsF .real :=
  r4113c18_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  r4113c18_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- 4.1.1.3 #23: splitting into three integrals. -/
theorem r4113c23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (cs : List Cond) (hcs : ∀ env, (∀ k ∈ cs, CondF I P env k) →
      ¬env "a" ^ 2 + -env "b" ^ 2 = 0 ∧ I.lt 1 (env "p")) :
    AntiderivRecHoldsF I P "x" cs rule23.body rule23.result rule23.integrals := by
  intro env hk t hF
  replace hcs := hcs env hk
  clear hk
  simp [rule23, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hr : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.sin (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hb20 hb30 hb2c hl1 tri hc0 hs0
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  r4113c23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients
    Toolkit.real_ne_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerCalc.real
      simp [rule23_nondegenerate, CondF, DefinedF, evalF, K.pow_two] at h
      tauto

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  r4113c23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerCalc.complex
      simp [rule23_nondegenerate, CondF, DefinedF, evalF, K.pow_two] at h
      tauto

theorem rule23_fractional_real : rule23.HoldsF .real :=
  r4113c23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients
    Toolkit.real_ne_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerCalc.real
      simp [rule23, CondF, DefinedF, evalF, K.pow_two] at h
      tauto

theorem rule23_fractional_complex : rule23.HoldsF .complex :=
  r4113c23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerCalc.complex
      simp [rule23, CondF, DefinedF, evalF, K.pow_two] at h
      tauto

/-- 4.1.1.3 #24: splitting into three integrals. -/
theorem r4113c24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body
      rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hl1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  have hr : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.cos (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb30 hb2c hl1 tri hc0 hs0
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real :=
  r4113c24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex :=
  r4113c24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- #10: at `a = b = e = 1`, `f = 0` the integrand is a constant, but the result divides by `f`. -/
theorem rule10_fractional_counterexample_real :
    ¬rule10.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then 0 else if s = "m" then -(3 * 2⁻¹) else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rule10.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule10, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env]
    exact ⟨⟨-2, (intValue?_eq _ _).2 (by norm_num)⟩, by norm_num⟩
  have ht1 : Real.tan 1 ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos
    (by linarith [Real.pi_gt_three])).ne'
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule10.body := by
    simp [rule10, DefinedF, evalF, PowerExt.real, Interp.real, env,
      Function.update]
    exact ⟨Or.inl (by linarith), ⟨hc1.ne', Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rule10.integrals, i.2 = J := by simp
    [rule10]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalF Interp.real PowerExt.real
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℝ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule10, DefinedF, evalF, recEnv, PowerExt.real, Interp.real, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm
  omega

/-- #11: at `a = b = e = 1`, `f = 0` the integrand is a constant, but the result divides by `f`. -/
theorem rule11_fractional_counterexample_real :
    ¬rule11.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then 0 else if s = "m" then 2⁻¹ else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rule11.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule11, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env]
    exact ⟨⟨0, (intValue?_eq _ _).2 (by norm_num)⟩, by norm_num⟩
  have ht1 : Real.tan 1 ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos
    (by linarith [Real.pi_gt_three])).ne'
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule11.body := by
    simp [rule11, DefinedF, evalF, PowerExt.real, Interp.real, env,
      Function.update]
    exact ⟨Or.inl (by linarith), ⟨hc1.ne', Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rule11.integrals, i.2 = J := by simp
    [rule11]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalF Interp.real PowerExt.real
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℝ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule11, DefinedF, evalF, recEnv, PowerExt.real, Interp.real, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm
  omega

/-- The same constants over `ℂ`. -/
theorem rule10_fractional_counterexample_complex :
    ¬rule10.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then 0 else if s = "m" then -(3 * 2⁻¹) else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rule10.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule10, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env]
    exact ⟨⟨-2, (intValue?_eq _ _).2 (by norm_num [Complex.cpow_neg_one])⟩, by norm_num⟩
  have hc2 : Complex.cos 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact_mod_cast hc1.ne'
  have hs2 : Complex.sin 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast hs1.ne'
  have ht1 : Complex.tan 1 ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs2 hc2
  have hb : (1 : ℂ) + Complex.sin 1 ∈ Complex.slitPlane := by
    have : (1 : ℂ) + Complex.sin 1 = ((1 + Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule10.body := by
    simp [rule10, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨Or.inl hb, ⟨hc2, Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rule10.integrals, i.2 = J := by simp
    [rule10]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalF Interp.complex PowerExt.complex
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule10, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm
  omega

/-- The same constants over `ℂ`. -/
theorem rule11_fractional_counterexample_complex :
    ¬rule11.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then 0 else if s = "m" then 2⁻¹ else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rule11.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule11, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env]
    exact ⟨⟨0, (intValue?_eq _ _).2 (by norm_num [Complex.cpow_neg_one])⟩, by norm_num⟩
  have hc2 : Complex.cos 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact_mod_cast hc1.ne'
  have hs2 : Complex.sin 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast hs1.ne'
  have ht1 : Complex.tan 1 ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs2 hc2
  have hb : (1 : ℂ) + Complex.sin 1 ∈ Complex.slitPlane := by
    have : (1 : ℂ) + Complex.sin 1 = ((1 + Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule11.body := by
    simp [rule11, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨Or.inl hb, ⟨hc2, Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rule11.integrals, i.2 = J := by simp
    [rule11]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalF Interp.complex PowerExt.complex
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule11, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm
  omega

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule2_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule2.x rule2.conditions rule2.body rule2.result
      rule2.integrals rule2.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalF, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := odd_param_succ K (m := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_of_pow K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "p" (by decide) hF)
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.sin u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.sin
      w) hφ0) ▸ K.base_ne (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨trivial, hcos, (env "a" + env "b" * I.sin u), (env "b"), I.sin u, hr0, h0b, hsin, rfl,
      fun N ha hb hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have fx : Function.update env "x" (env "b" * I.sin u) "x" = N.mon 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [Bases.mon, ha, hb, ht, mul_comm])
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.sin u))) = N.mon (-1) 2 2 0 := N.mon_of_mul
      ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination he)
      hq
    have g2 : (env "a" + (env "b" * I.sin u)) = N.mon 1 0 0 0 := N.mon_self ha
    have vg2 : evalF I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.sin w))) hφ).trans g2
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "p") K vtan hp (.shift (m := "m") (z := -jp) K
      (.app2 _ (S.var (by decide)) (.to_var (hT.trans hy.symm))) vg2 ⟨trivial, ⟨⟨trivial, ⟨trivial,
      trivial⟩⟩, ((Fixed.inv K (.int 2) (by norm_num)) _ (.update (x := "x") (N := "I1") _)).1⟩⟩
      (show (env "m" + ((((-1 : ℤ) : 𝕜) * (env "p" + ((1 : ℤ) : 𝕜))) * P.pow (((2 : ℤ) : 𝕜)) ((-1 :
      ℤ) : 𝕜))) = env "m" + ((-jp : ℤ) : 𝕜) from (by
          rw [hp]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K (.var fx) (S.int_var (m := "p") hp (by decide)))) (.pow K (.pow K ⟨⟨trivial, ⟨trivial,
      trivial⟩⟩, g1⟩ (.half K (.add (S.int_var (m := "p") hp (by decide)) (.lit 1)) (jp) (by ring)))
      (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule2_fractional_real : CRule.HoldsF rule2 .real :=
  rule2_substF PowerCalc.real FunCalc.real

theorem rule2_fractional_complex : CRule.HoldsF rule2 .complex :=
  rule2_substF PowerCalc.complex FunCalc.complex

theorem rule16_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule16.x rule16.conditions rule16.body rule16.result
      rule16.integrals rule16.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := odd_param_succ K (m := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_of_pow K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "p" (by decide) hF)
    refine ⟨trivial, hcos, 1, env "b", I.sin u, one_ne_zero, h0b, hsin, rfl, fun N ha hb hc' ht hφ
      => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have fx : Function.update env "x" (env "b" * I.sin u) "x" = N.mon 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [Bases.mon, ha, hb, ht, mul_comm])
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 - (env "b" * I.sin u) ^ 2 = N.mon 0 2 2 0 := N.mon_of (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "p") K vtan hp (.of_agree (.pow (.app2 _ (S.var
      (by decide)) (.to_var (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K (.var fx)
      (S.int_var (m := "p") hp (by decide)))) (.pow K (.pow K (.sub_square_var K hy (S.square (m :=
      "b") K (by decide)) q1) (.half K (.add (S.int_var (m := "p") hp (by decide)) (.lit 1)) (jp) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule16_fractional_real : CRule.HoldsF rule16 .real :=
  rule16_substF PowerCalc.real FunCalc.real

theorem rule16_fractional_complex : CRule.HoldsF rule16 .complex :=
  rule16_substF PowerCalc.complex FunCalc.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule14_fractional_real : CRule.HoldsF rule14 .real :=
  trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hb₀ : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : ∃ k : ℤ, env "p" * 2⁻¹ = k := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 2) rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_int (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" * σ * (env "b" * env "f")⁻¹, fun v => env "b" * Real.sin (env "e" + env
      "f" * v), fun v hF => ?_⟩
    dsimp only [rule14, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.sum_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_pair x₁ x₃
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    have hs : Real.sin (env "e" + env "f" * v) ≠ 0 := left_ne_zero_of_mul (hF.1.2.elim (fun h =>
      h.ne') fun h => h.1)
    have hp' : ∃ k : ℤ, env "p" = k := hp.imp' (2 * ·) fun k h => by push_cast; linarith
    have k₁ : 0 < env "b" * Real.sin (env "e" + env "f" * v) ∨ env "b" * Real.sin (env "e" + env "f"
      * v) ≠ 0 ∧ ∃ k : ℤ, env "p" = k := .inr ⟨mul_ne_zero hb₀ hs, hp'⟩
    have eb : env "b" ^ env "p" = env "a" ^ env "p" := by
      rw [RealRule.rpow_even hp, RealRule.rpow_even (u := env "a") hp, (sq_eq_sq_iff_abs_eq_abs _
        _).1 (show env "b" ^ 2 = env "a" ^ 2 by linarith)]
    have ei : (Real.cos (env "e" + env "f" * v))⁻¹ ^ env "p" = (|Real.cos (env "e" + env "f" * v)| ^
      env "p")⁻¹ := by
      rw [RealRule.rpow_even hp, abs_inv, Real.inv_rpow (abs_nonneg _)]
    have e₁ : env "a" + -1 * (env "b" * Real.sin (env "e" + env "f" * v)) = env "a" + -1 * env "b" *
      Real.sin (env "e" + env "f" * v) := by ring
    have e₃ : (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ (env "m" + -1 * (env "p" + 1)
      * 2⁻¹) = (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" * ((env "a" + env
      "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ := by
      rw [← Real.rpow_neg x₁.le, ← Real.rpow_add x₁]
      ring_nf
    have e₄ : ((env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ *
      ((env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ = (env
      "a" ^ env "p" * |Real.cos (env "e" + env "f" * v)| ^ env "p" * (env "a" * |Real.cos (env "e" +
      env "f" * v)|))⁻¹ := by
      rw [← mul_inv, RealRule.rpow_half_add_one x₁ x₂ hac x₃, p₁, x₄]
    have q₁ := (Real.rpow_pos_of_pos x₂ ((env "p" + 1) * 2⁻¹)).ne'
    rw [s₀, e₁]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD.const_mul (env "b"), mul_ne_zero hb₀ hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      exact s₂.symm
    · rw [RealRule.mul_int hp', RealRule.mul_int hp', ei, eb, e₃]
      rw [show ∀ B M U W Z : ℝ, B * (M * U) * W * Z = B * M * (U * W) * Z from fun _ _ _ _ _ => by
        ring, e₄]
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize (Real.sin (env "e" + env "f" * v)) ^ env "p" = B at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(B * M) * s₂

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * m - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * m + -1 * 1) * I.cos (e + f * x) ≠ 0 := by
    rw [show a * f * (2 * m + -1 * 1) * I.cos (e + f * x) = a * I.cos (e + f * x) * f *
        (2 * m - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) ((L.fn.tan_ne _ H4))) (H1)) (hn1)
  have hn3 : a ^ 2 * (2 * m + -1 * 1) ≠ 0 := by
    rw [show a ^ 2 * (2 * m + -1 * 1) = (2 * m - 1) * a ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨hp2.1, pow_ne_zero _ ((L.fn.tan_ne _ H4))⟩, ⟨⟨H5, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos (e + f * x) * I.tan
      (e + f * x) + I.sin (e + f * x)))) / I.cos (e + f * x)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) m * b ^ 2 * m) / (a *
      (2 * m - 1) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * (2 * a * m * I.sin
      (e + f * x) ^ 2 + a * m - a * I.sin (e + f * x) ^ 2 + 2 * b * m * I.sin
      (e + f * x) ^ 3 - b * I.sin (e + f * x) ^ 3))) / ((2 * m - 1) * a ^ 2 * I.cos
      (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H4)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : 2 * m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * m - 1 = 2 * m + -1 * 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_reduction Laws.real .real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_reduction Laws.complex .complex

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, Ho1, -, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h => Ho1 ⟨0, by push_cast; linear_combination (1) * h⟩
  have hn2 : b * f * m * I.cos (e + f * x) ≠ 0 := by
    rw [show b * f * m * I.cos (e + f * x) = b * I.cos (e + f * x) * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) ((L.fn.tan_ne _ H4))) (H1)) (hn1)
  have hn3 : b * m ≠ 0 := by
    rw [show b * m = b * m by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, pow_ne_zero _ ((L.fn.tan_ne _ H4))⟩, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos (e + f * x) * I.tan
      (e + f * x) + I.sin (e + f * x)))) / I.cos (e + f * x)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * (m + 1))) / (m * I.cos
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_reduction Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_reduction Laws.complex

/-- `rule10` where the denominators of the result are not zero. -/
def rule10_nondegenerate : CRule := {rule10 with
  id := rule10.id ++ "_nondegenerate"
  conditions := rule10.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule10_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
        rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  refine L.reduction (derivative% rule10_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10_nondegenerate, rule10, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Ho1, H1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hw1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination a * h - hq1)];
        ring)
  have hw2 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by linear_combination hq1 + b * h)];
        ring)
  obtain ⟨H2, H3, H4⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H2 (by push_cast; ring)
  have hb1 : (a + b * I.sin (e + f * x)) ^ k1 = (a + b * I.sin (e + f * x)) ^ k1 := rfl
  have hp1 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1 H2
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 + 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x)) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 + 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x)) := hz1
  have hp2 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + 1) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x)))) (k1 + 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + 1 + -1) (r :=
      I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1
      (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H4 (by linear_combination I.tan (e + f * x) * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan hn1
  have hn4 : a * f * I.tan (e + f * x) ≠ 0 := by
    rw [show a * f * I.tan (e + f * x) = a * f * I.tan (e + f * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hw1) (H1)) (hn1)
  refine ⟨⟨hp2.1, hn2⟩, ⟨⟨⟨hp2.1, H3, hn4⟩, pow_ne_zero _ (hw2)⟩,
      fun _ => FnDeriv.tan L.fn H3 rfl⟩, ?_⟩
  refine eq_of_relation ((-((a + b * I.sin (e + f * x)) ^ k1 * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * a ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) *
      (k1 : 𝕜) + 3 * a ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) * I.tan
      (e + f * x) + 2 * a ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 3 * a ^ 3 * I.sin
      (e + f * x) ^ 2 + 2 * a ^ 2 * b * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) * (k1 : 𝕜) + 3 * a ^ 2 * b * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) - 2 * a ^ 2 * b * I.cos (e + f * x) * I.tan (e + f * x) *
      (k1 : 𝕜) - a ^ 2 * b * I.cos (e + f * x) * I.tan (e + f * x) + 2 * a ^ 2 * b * I.sin
      (e + f * x) ^ 3 * (k1 : 𝕜) + 3 * a ^ 2 * b * I.sin (e + f * x) ^ 3 - 2 * a ^ 2 * b * I.sin
      (e + f * x) * (k1 : 𝕜) - a ^ 2 * b * I.sin (e + f * x) - 2 * a * b ^ 2 * I.cos
      (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) * (k1 : 𝕜) - 3 * a * b ^ 2 * I.cos
      (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) - 2 * a * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - 3 * a * b ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) * (k1 : 𝕜) + 3 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) - 2 * b ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) - 2 * b ^ 3 * I.sin (e + f * x) ^ 3))) / (2 * a * I.cos (e + f * x) * I.sin
      (e + f * x) * b ^ 2 * I.tan (e + f * x) ^ 2)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_relation ((-((a + b * I.sin (e + f * x)) ^ k1 * b * I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1))) / (2 * a * I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-((a + b * I.sin (e + f * x)) ^ k1 * I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * a * I.sin (e + f * x) * (k1 : 𝕜) + 3 * a * I.sin
      (e + f * x) + 2 * b * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 3 * b * I.sin
      (e + f * x) ^ 2 - 2 * b * (k1 : 𝕜) - b))) / (2 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2)) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H3)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.tan (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  field_simp
  ring

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
    rule10_nondegenerate_reduction Laws.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
    rule10_nondegenerate_reduction Laws.complex

/-- `rule11` where the denominators of the result are not zero. -/
def rule11_nondegenerate : CRule := {rule11 with
  id := rule11.id ++ "_nondegenerate"
  conditions := rule11.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule11_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
        rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  refine L.reduction (derivative% rule11_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11_nondegenerate, rule11, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hq1, ⟨k1, hi1⟩, -, H1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hw1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination a * h - hq1)];
        ring)
  obtain ⟨H2, H3, H4⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H2 (by push_cast; ring)
  have hb1 : (a + b * I.sin (e + f * x)) ^ k1 = (a + b * I.sin (e + f * x)) ^ k1 := rfl
  have hp1 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1 H2
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := hz1
  have hp2 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x))⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H4 (by linear_combination I.tan (e + f * x) * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan hn1
  have hn4 : f * I.tan (e + f * x) ≠ 0 := by
    rw [show f * I.tan (e + f * x) = f * I.tan (e + f * x) by ring]
    exact mul_ne_zero (H1) (hn1)
  refine ⟨⟨hp1.1, hn2⟩, ⟨⟨⟨hp1.1, H3, hn4⟩, hw1⟩, fun _ => FnDeriv.tan L.fn H3 rfl⟩, ?_⟩
  refine eq_of_relation ((-((a + b * I.sin (e + f * x)) ^ k1 * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1) * (a * I.sin (e + f * x) - b))) / (2 * a * I.sin
      (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_relation ((-((a + b * I.sin (e + f * x)) ^ k1 * b * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1))) / (2 * I.cos (e + f * x) * I.tan (e + f * x) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-((a + b * I.sin (e + f * x)) ^ k1 * I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1))) / (2 * a * I.cos (e + f * x) * I.tan
      (e + f * x) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H3)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.tan (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
    rule11_nondegenerate_reduction Laws.real

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex :=
    rule11_nondegenerate_reduction Laws.complex

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H7 (by linear_combination I.tan (e + f * x) ^ 3 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan hn1
  have hn3 : I.sin (e + f * x) ^ 3 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 3 = I.sin (e + f * x) ^ 3 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : 3 * a ^ 2 * b * f * ((k1 : 𝕜) / 2 + 1) * I.sin (e + f * x) ^ 2 ≠ 0 := by
    rw [show 3 * a ^ 2 * b * f * ((k1 : 𝕜) / 2 + 1) * I.sin (e + f * x) ^ 2 = (3 / 2) * b * f *
        ((k1 : 𝕜) + 2) * a ^ 2 * I.sin (e + f * x) ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))
        (hn4)) (pow_ne_zero _ H2)) (pow_ne_zero _ hn2)
  have hn6 : 3 * a ^ 2 * b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 3 * a ^ 2 * b * ((k1 : 𝕜) / 2 + 1) = (3 / 2) * b * ((k1 : 𝕜) + 2) * a ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn4)) (pow_ne_zero _ H2)
  refine ⟨⟨hp1.1, hn3⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4))
      (hn3)⟩, hp1.1, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2) * (24 * a ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) + 24 * a ^ 3 * I.sin (e + f * x) ^ 3 - 24 * a ^ 3 * I.sin
      (e + f * x) - 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + 12 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) ^ 2 + 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) + 12 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * b * I.sin (e + f * x) ^ 4 - 24 * a ^ 2 * b * I.sin
      (e + f * x) ^ 2 - a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) - 8 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) - a * b ^ 2 * I.sin
      (e + f * x) ^ 3 * (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) - 8 * a * b ^ 2 * I.sin (e + f * x) ^ 3 + a * b ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 - 6 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) + 8 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - 8 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 - b ^ 3 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 8 * b ^ 3 * I.sin (e + f * x) ^ 4 + b ^ 3 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 3 * I.sin
      (e + f * x) ^ 2)) / (6 * b * ((k1 : 𝕜) + 2) * a ^ 2 * I.cos (e + f * x) ^ 3 * I.sin
      (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (24 * a ^ 3 * I.sin
      (e + f * x) - 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) - 12 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * b * I.sin (e + f * x) ^ 2 - a * b ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) - 8 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) - 8 * b ^ 3 * I.sin (e + f * x) ^ 2)) / (6 * b *
      ((k1 : 𝕜) + 2) * a ^ 2 * I.cos (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hn7 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn4)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real .real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex .complex

theorem rule21_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.reduction (derivative% rule21) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, -, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H8 (by linear_combination I.tan (e + f * x) ^ 3 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan hn1
  have hn3 : I.sin (e + f * x) ^ 2 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 2 = I.sin (e + f * x) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  refine ⟨⟨H6, hn3⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4))
      (pow_ne_zero _ (hn2))⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (H2))) (H4)) (hn3)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (H2))⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2) * (24 * a ^ 2 * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * I.sin (e + f * x) ^ 4 - 24 * a ^ 2 * I.sin
      (e + f * x) ^ 2 - b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 6 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - 8 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 - b ^ 2 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 6 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 8 * b ^ 2 * I.sin (e + f * x) ^ 4 + b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 2 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 2 * I.sin
      (e + f * x) ^ 2)) / (24 * a ^ 2 * I.cos (e + f * x) ^ 3 * I.sin (e + f * x) ^ 4 * I.tan
      (e + f * x) ^ 4)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (24 * a ^ 2 * I.cos
      (e + f * x) ^ 2 - 24 * a ^ 2 * I.sin (e + f * x) ^ 2 + b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 2 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 2 * I.sin
      (e + f * x) ^ 2))) / (24 * a ^ 2 * I.cos (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H7)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_reduction Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_reduction Laws.complex

theorem rule22_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.reduction (derivative% rule22) rfl (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H9 (by linear_combination I.tan (e + f * x) ^ 5 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan hn1
  have hn3 : I.sin (e + f * x) ^ 4 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 4 = I.sin (e + f * x) ^ 4 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : (k1 : 𝕜) - 2 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination (1 / 2) * h)
  have hn5 : (k1 : 𝕜) ≠ 0 := fun h => H6 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp <;> ring), h, zero_mul])
  have hn6 : b ^ 2 * f * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) * I.sin (e + f * x) ^ 3 ≠ 0 := by
    rw [show b ^ 2 * f * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) * I.sin (e + f * x) ^ 3 =
        (1 / 4) * ((k1 : 𝕜) - 2) * f * (k1 : 𝕜) * b ^ 2 * I.sin (e + f * x) ^ 3 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4))
        (H5)) (hn5)) (pow_ne_zero _ H4)) (pow_ne_zero _ hn2)
  have hn7 : 20 * a ^ 2 * b ^ 2 * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) ≠ 0 := by
    rw [show 20 * a ^ 2 * b ^ 2 * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) = 5 * ((k1 : 𝕜) - 2) *
        (k1 : 𝕜) * a ^ 2 * b ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5))
        (pow_ne_zero _ H3)) (pow_ne_zero _ H4)
  refine ⟨⟨H7, hn3⟩, ⟨⟨⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H5))
      (pow_ne_zero _ (hn2))⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (H3))) (H5)) (hn3)⟩, hp1.1, hn6⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (H4) (H5)) (H6)) (pow_ne_zero _ (hn2))⟩, hn7⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 - I.cos (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) + I.sin
      (e + f * x) ^ 2) * (I.cos (e + f * x) ^ 2 * I.tan (e + f * x) ^ 2 + I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x) ^ 2) * (960 * a ^ 4 * I.cos
      (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 + 960 * a ^ 4 * I.sin
      (e + f * x) ^ 4 - 960 * a ^ 4 * I.sin (e + f * x) ^ 2 + 160 * a ^ 3 * b * I.cos
      (e + f * x) ^ 2 * I.sin (e + f * x) ^ 3 * (k1 : 𝕜) + 160 * a ^ 3 * b * I.sin
      (e + f * x) ^ 5 * (k1 : 𝕜) - 160 * a ^ 3 * b * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 + 320 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) ^ 4 - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 6 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 6 - 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) + 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 + 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.sin (e + f * x) ^ 4 * (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.sin (e + f * x) ^ 4 * (k1 : 𝕜) - b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 4 + 16 * b ^ 4 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 3 - 76 * b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 96 * b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜)))) / (80 * ((k1 : 𝕜) - 2) * (k1 : 𝕜) * a ^ 2 * b ^ 2 * I.cos
      (e + f * x) ^ 5 * I.sin (e + f * x) ^ 6 * I.tan (e + f * x) ^ 6)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (960 * a ^ 4 * I.sin
      (e + f * x) ^ 2 + 160 * a ^ 3 * b * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) + 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 - 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 4 *
      (k1 : 𝕜) - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 - 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜)))) / (80 * ((k1 : 𝕜) - 2) *
      (k1 : 𝕜) * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 6 * I.tan (e + f * x) ^ 6)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hn8 : (k1 : 𝕜) / 2 + -1 * 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + -1 * 1 = (1 / 2) * ((k1 : 𝕜) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn4)
  rw [show (k1 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + -1 * 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_reduction Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_reduction Laws.complex

end

end OSR.Rubi.S4_1_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_1_3.rule24_fractional_complex : OSR.Rubi.S4_1_1_3.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_3.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_3.rule24, OSR.Rubi.S4_1_1_3.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_3.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_3.rule24_fractional_real : OSR.Rubi.S4_1_1_3.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_3.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_3.rule24, OSR.Rubi.S4_1_1_3.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_3.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_3.rule24_real : OSR.Rubi.S4_1_1_3.rule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_3.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_3.rule24, OSR.Rubi.S4_1_1_3.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_3.rule24_nondegenerate_real

theorem OSR.Rubi.S4_1_1_3.rule1_listRule1_fractional_complex : OSR.Rubi.S4_1_1_3.rule1_listRule1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_3.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1, OSR.Rubi.S4_1_1_3.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_1_3.rule1_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_3.rule1_listRule1_fractional_real : OSR.Rubi.S4_1_1_3.rule1_listRule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_3.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1, OSR.Rubi.S4_1_1_3.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_1_3.rule1_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_3.rule1_listRule1_real : OSR.Rubi.S4_1_1_3.rule1_listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_3.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1, OSR.Rubi.S4_1_1_3.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule1_listRule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_1_3.rule1_nondegenerate_real

theorem OSR.Rubi.S4_1_1_3.rule3_complex : OSR.Rubi.S4_1_1_3.rule3.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_1_3.rule3_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_1_3.rule3, OSR.Rubi.S4_1_1_3.rule3_nondegenerate, OSR.Rubi.S4_1_1_3.amplitude]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      have h2 := h (.eq (.var "p") (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_1_3.rule3_nondegenerate_complex

theorem OSR.Rubi.S4_1_1_3.rule3_real : OSR.Rubi.S4_1_1_3.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_3.rule3_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_1_3.rule3, OSR.Rubi.S4_1_1_3.rule3_nondegenerate, OSR.Rubi.S4_1_1_3.amplitude]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      have h1 := h (.int (.var "m")) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      have h2 := h (.eq (.var "p") (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_1_3.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_1_3.rule3_nondegenerate_real

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi.S4_1_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 4.1.1.3 #13: splitting into two integrals. -/
theorem r4113c13_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body
      rule13.result rule13.integrals := by
  intro env hcs t hF
  simp [rule13, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_of_closed_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (h1.add h2).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hb10 hb30 tri hc0 hs0
  grind

theorem rule13_fractional_real : rule13.HoldsF .real :=
  r4113c13_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  r4113c13_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = 2 * (k2 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * (1 / I.cos
        (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.sin (e + f * x) ^ (2 * k2) = (I.sin (e + f * x) ^ k2) ^ 2 := zpow_shift (n :=
      k2) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (e + f * x) ^ (-(2 * k2)) = ((I.cos (e + f * x) ^ k2) ^ 2)⁻¹ := zpow_shift (n :=
      k2) (L.fn.tan_ne _ H6) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.int_pow (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := 2 * (k2 : 𝕜)) (r :=
      (I.sin (e + f * x) ^ k2) ^ 2 * ((I.cos (e + f * x) ^ k2) ^ 2)⁻¹) (2 * k2)
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * I.cos (e + f * x) ^
          (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (e + f * x)),
            show (-1 : ℤ) * (2 * k2) = -(2 * k2) by ring, hz1, hz2])
  have hp2 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hz3 : a ^ (2 * k2) = (a ^ k2) ^ 2 := zpow_shift (n := k2) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.int_pow (v := a) (e := 2 * (k2 : 𝕜)) (r := (a ^ k2) ^ 2) (2 * k2) (H3)
      (by push_cast; ring) (hz3)
  have hp4 := L.int_pow (v := I.sin (e + f * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (e + f * x) ^ k2) ^ 2) (2 * k2) (hn1)
      (by push_cast; ring) (hz1)
  have hz4 : (a + b * I.sin (e + f * x)) ^ (k1 - k2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ k2)⁻¹ := zpow_shift₂ (m := k1) (n := k2)
      (L.pow.ne_zero _ _ H8) 1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + -1 * (2 *
      (k2 : 𝕜)) * 2⁻¹) (r := (a + b * I.sin (e + f * x)) ^ k1 * ((a + b * I.sin
      (e + f * x)) ^ k2)⁻¹) (k1 - k2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hz5 : I.cos (e + f * x) ^ (2 * k2) = (I.cos (e + f * x) ^ k2) ^ 2 := zpow_shift (n := k2)
      (L.fn.tan_ne _ H6) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : (a + b * I.sin (e + f * x)) ^ (-k2) = ((a + b * I.sin (e + f * x)) ^ k2)⁻¹ :=
      zpow_shift (n := k2) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp6 := L.int_pow (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      2 * (k2 : 𝕜) * 2⁻¹) (r := (a ^ k2) ^ 2 * (I.cos (e + f * x) ^ k2) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H3)) (pow_ne_zero _
      ((L.fn.tan_ne _ H6)))) (inv_ne_zero ((L.pow.ne_zero _ _ H8))))
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k2 = 2 * k2 by ring, show (-1 : ℤ) * k2 = -k2 by ring, hz3, hz5, hz6])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, hp5.1⟩, hp6.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k2 H3)))
      (pow_ne_zero _ ((zpow_ne_zero k2 (L.fn.tan_ne _ H6))))) (inv_ne_zero ((zpow_ne_zero k2
      (L.pow.ne_zero _ _ H8))))⟩, hp3.1, ?_⟩
  have hx3 : (a + b * I.sin (e + f * x)) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H8))
  have hx4 : a ^ k2 ≠ 0 := (zpow_ne_zero k2 H3)
  have hx5 : I.cos (e + f * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.fn.tan_ne _ H6))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize X1 ^ k2 = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k2 = X6 at *
  generalize (a + b * X2) ^ k2 = X7 at *
  field_simp <;> ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_reduction Laws.complex

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a * (I.cos (e + f * x))⁻¹ + -1 * b * (I.sin (e + f * x) * (I.cos
      (e + f * x))⁻¹) = a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have hi : I.cos (e + f * x) * (I.cos (e + f * x))⁻¹ = 1 := mul_inv_cancel₀ (by
      first
        | exact L.fn.sec_ne _ (by tauto)
        | exact L.fn.tan_ne _ (by tauto))
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination (I.cos (e + f * x))⁻¹ * I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * (I.cos
        (e + f * x))⁻¹ * L.fn.sq (e + f * x) + a ^ 2 * I.cos (e + f * x) * hi
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_shift (n := k1) H4 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := a) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2) (2 * k1) (H4)
      (by push_cast; ring) (hz1)
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hp3 := L.int_pow (v := (I.cos (e + f * x))⁻¹) (e := -1 * (k1 : 𝕜)) (r := I.cos
      (e + f * x) ^ k1) (-k1) (inv_ne_zero ((L.fn.tan_ne _ H6)))
      (by push_cast; ring) (by
      rw [show (I.cos (e + f * x))⁻¹ = I.cos (e + f * x) ^ (-1 : ℤ) by
          (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), ← zpow_mul (I.cos
            (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring])
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hz2 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_shift (n := k1)
      (L.fn.tan_ne _ H6) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : a ^ (-(2 * k1)) = ((a ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹) (e := -1 *
      (k1 : 𝕜)) (r := (I.cos (e + f * x) ^ k1)⁻¹ * ((a ^ k1) ^ 2)⁻¹ * (a + b * I.sin
      (e + f * x)) ^ k1) (-k1) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H4)) ((L.fn.tan_ne _ H6)))
      (inv_ne_zero ((L.pow.ne_zero _ _ H8))))
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹ = I.cos (e + f * x) * a ^
          (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (a + b * I.sin (e + f * x)), show (2 : ℤ) * (-k1) = -(2 * k1) by
            ring, show (-1 : ℤ) * (-k1) = k1 by ring, hz2, hz3])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H6, H7⟩, (L.fn.sec_of _ (L.fn.tan_ne _ H6)), hp3.1⟩, ⟨(L.fn.sec_of _
      (L.fn.tan_ne _ H6)), H6⟩, hp4.1⟩, hp2.1, ?_⟩
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.tan_ne _ H6))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * (X2 * X1⁻¹)) p = X3 at *
  generalize (a + b * X2) ^ k1 = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp <;> ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_reduction Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_reduction Laws.complex

end

end OSR.Rubi.S4_1_1_3
