module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.NextOosSupport
public import OSR.Handoff.SourceComplexWitness
public import OSR.Handoff.TrigPowerShift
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
public import OSR.Toolkit.LocalSimp.ComplexSourcesA
public import OSR.Toolkit.LocalSimp.Lp40ElementaryProofs
public import OSR.Toolkit.LocalSimp.Lp43ElementaryProofs
public import OSR.Toolkit.LocalSimp.Lp43ElementaryWitnesses
public import OSR.Toolkit.LocalSimp.Lp51ElementaryKernel
public import OSR.Toolkit.LocalSimp.Lp51ElementaryTangent
public import OSR.Toolkit.LocalSimp.RealSourcesC
public import OSR.Toolkit.LocalSimp.SourceTanPowers
public import OSR.Toolkit.Lp42ElementarySupport
public import OSR.Toolkit.Lp43ElementaryTriple
public import OSR.Toolkit.Lp43ElementaryWitnesses
public import OSR.Toolkit.Lp51ElementaryKernel
public import OSR.Toolkit.Lp51ElementaryTangent
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_1_1
public import OSR.Toolkit.SourceWitness

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_3

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesA_intAtP9 _root_.OSR.Toolkit.complexSourcesA_intAtP8 _root_.OSR.Toolkit.complexSourcesA_intAtP7 _root_.OSR.Toolkit.complexSourcesA_intAtP6 _root_.OSR.Toolkit.complexSourcesA_intAtP5 _root_.OSR.Toolkit.complexSourcesA_intAtP4 _root_.OSR.Toolkit.complexSourcesA_intAtP3 _root_.OSR.Toolkit.complexSourcesA_intAtP2 _root_.OSR.Toolkit.complexSourcesA_intAtP14 _root_.OSR.Toolkit.complexSourcesA_intAtP13 _root_.OSR.Toolkit.complexSourcesA_intAtP12 _root_.OSR.Toolkit.complexSourcesA_intAtP11 _root_.OSR.Toolkit.complexSourcesA_intAtP10 _root_.OSR.Toolkit.complexSourcesA_intAtP1 _root_.OSR.Toolkit.complexSourcesA_intAtP0 _root_.OSR.Toolkit.complexSourcesA_intAtN9 _root_.OSR.Toolkit.complexSourcesA_intAtN8 _root_.OSR.Toolkit.complexSourcesA_intAtN7 _root_.OSR.Toolkit.complexSourcesA_intAtN6 _root_.OSR.Toolkit.complexSourcesA_intAtN5 _root_.OSR.Toolkit.complexSourcesA_intAtN4 _root_.OSR.Toolkit.complexSourcesA_intAtN3 _root_.OSR.Toolkit.complexSourcesA_intAtN2 _root_.OSR.Toolkit.complexSourcesA_intAtN14 _root_.OSR.Toolkit.complexSourcesA_intAtN13 _root_.OSR.Toolkit.complexSourcesA_intAtN12 _root_.OSR.Toolkit.complexSourcesA_intAtN11 _root_.OSR.Toolkit.complexSourcesA_intAtN10 _root_.OSR.Toolkit.complexSourcesA_intAtN1 _root_.OSR.Toolkit.complexSourcesA_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesA_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesA_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesA_add_cos_one_ne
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

noncomputable def env_rubi_4_1_1_3_r3 : String → ℂ := (fun s => if s = "m" then (1 : ℂ) else if s = "p" then (2 : ℂ) else 0)

/-- complex: counterexample at x=1 with m=1, p=2, other parameters 0. The source conditions hold and the integrand is defined near x=1. A residual integrand is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_1_3_r3_refuted_complex). -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  apply not_antiderivRecHolds_integrand env_rubi_4_1_1_3_r3 (1)
  · cnorm rule3 env_rubi_4_1_1_3_r3
  · source_complex_near rule3 env_rubi_4_1_1_3_r3
  · refine ⟨rule3.integrals[0]!, by simp [rule3], ?_⟩
    cnorm rule3 env_rubi_4_1_1_3_r3

end

section
attribute [local simp] _root_.OSR.Toolkit.lp40ElementaryProofs_iZeroreal _root_.OSR.Toolkit.lp40ElementaryProofs_iZerocomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iTworeal _root_.OSR.Toolkit.lp40ElementaryProofs_iTwocomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iOnereal _root_.OSR.Toolkit.lp40ElementaryProofs_iOnecomplex _root_.OSR.Toolkit.lp40ElementaryProofs_iNegreal _root_.OSR.Toolkit.lp40ElementaryProofs_iNegcomplex
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule18_real : rule18.Holds .real := by
  apply S4.lp40ElementaryProofs_replace_one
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
  apply S4.lp40ElementaryProofs_replace_one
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
  conditions := rule24.conditions ++ [.ne (.var "a") (.int 0)] }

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
attribute [local simp] _root_.OSR.Toolkit.lp43ElementaryProofs_intZ _root_.OSR.Toolkit.lp43ElementaryProofs_intTh _root_.OSR.Toolkit.lp43ElementaryProofs_intT _root_.OSR.Toolkit.lp43ElementaryProofs_intS _root_.OSR.Toolkit.lp43ElementaryProofs_intO _root_.OSR.Toolkit.lp43ElementaryProofs_intM6 _root_.OSR.Toolkit.lp43ElementaryProofs_intM4 _root_.OSR.Toolkit.lp43ElementaryProofs_intM3 _root_.OSR.Toolkit.lp43ElementaryProofs_intM2 _root_.OSR.Toolkit.lp43ElementaryProofs_intM1 _root_.OSR.Toolkit.lp43ElementaryProofs_intF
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
  have pStep1 := S4_1.bump (env "g" * (Real.tan (env "e" + env "f" * t))) p 1 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have hpShift2 : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 := S4_1.bump (env "g" * (Real.tan (env "e" + env "f" * t))) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have identity := r4113c24_algebra (env "a") (env "b") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.tan (env "e" + env "f" * t)))^p) repair hc gp.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)])
  rw [←Real.tan_eq_sin_div_cos] at identity
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep1 pStep2
  norm_num [rule24, rule24_nondegenerate, S4_1.coeffs3,S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow,hp,hpShift1,hpShift2]
  and_intros <;> first | (solve | simpa only [pStep1,pStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto)

end

section
attribute [local simp] _root_.OSR.Toolkit.lp43ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp43ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp43ElementaryWitnesses_intT _root_.OSR.Toolkit.lp43ElementaryWitnesses_intS _root_.OSR.Toolkit.lp43ElementaryWitnesses_intO _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp43ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4113c24Nondeg_real_applies : ∃ env t, Toolkit.lp43ElementaryWitnesses_AdmitsNonzero rule24_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rule24, rule24_nondegenerate, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem r4113c24_necessary (extra : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" (rule24.conditions ++ extra) rule24.body rule24.result rule24.integrals)
    (env : String → ℝ) (gs : ∀ g ∈ rule24.conditions ++ extra, g.Holds .real env)
    (t : ℝ) (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule24.body) :
    env "a" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.result3_defined rule24.body rule24.result (rule24.integrals[0]!).2 (rule24.integrals[1]!).2 (rule24.integrals[2]!).2 (rule24.conditions ++ extra) valid env gs t source
  norm_num [rule24,Toolkit.lp43ElementaryTriple_holes,Defined,eval,Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule24_counterexample_real : ¬ rule24.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 0 else if s = "p" then -2 else 1
  intro valid
  have gs : ∀ c ∈ rule24.conditions ++ [],c.Holds .real env := by norm_num [rule24, rule24_nondegenerate, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) rule24.body := by
    filter_upwards with v
    norm_num [rule24, rule24_nondegenerate, env, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have h := r4113c24_necessary [] valid env gs 1 src
  simp [env] at h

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
attribute [local simp] _root_.OSR.Toolkit.lp51ElementaryKernel_intZ _root_.OSR.Toolkit.lp51ElementaryKernel_intTh _root_.OSR.Toolkit.lp51ElementaryKernel_intT _root_.OSR.Toolkit.lp51ElementaryKernel_intS _root_.OSR.Toolkit.lp51ElementaryKernel_intO _root_.OSR.Toolkit.lp51ElementaryKernel_intM6 _root_.OSR.Toolkit.lp51ElementaryKernel_intM4 _root_.OSR.Toolkit.lp51ElementaryKernel_intM3 _root_.OSR.Toolkit.lp51ElementaryKernel_intM2 _root_.OSR.Toolkit.lp51ElementaryKernel_intM1 _root_.OSR.Toolkit.lp51ElementaryKernel_intF _root_.OSR.Toolkit.lp51ElementaryKernel_cintZ _root_.OSR.Toolkit.lp51ElementaryKernel_cintTh _root_.OSR.Toolkit.lp51ElementaryKernel_cintT _root_.OSR.Toolkit.lp51ElementaryKernel_cintS _root_.OSR.Toolkit.lp51ElementaryKernel_cintO _root_.OSR.Toolkit.lp51ElementaryKernel_cintM6 _root_.OSR.Toolkit.lp51ElementaryKernel_cintM4 _root_.OSR.Toolkit.lp51ElementaryKernel_cintM3 _root_.OSR.Toolkit.lp51ElementaryKernel_cintM2 _root_.OSR.Toolkit.lp51ElementaryKernel_cintM1 _root_.OSR.Toolkit.lp51ElementaryKernel_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem r4113c9_real_empty (env:String → ℝ) (gs : ∀ c ∈ rule9.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) rule9.body) : False := by
  have g := gs _ (show rule9.conditions[1]! ∈ rule9.conditions by simp [rule9])
  norm_num [rule9,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [rule9,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega

theorem rule9_real : rule9.Holds .real := by
  intro env gs t hs
  exact (r4113c9_real_empty env gs t hs.self_of_nhds).elim

theorem r4113c9_complex_empty (env:String → ℂ) (gs : ∀ c ∈ rule9.conditions,c.Holds .complex env)
    (t:ℂ) (hs:Defined Interp.complex (Function.update env "x" t) rule9.body) : False := by
  have g := gs _ (show rule9.conditions[1]! ∈ rule9.conditions by simp [rule9])
  norm_num [rule9,Cond.Holds,Defined,eval,Interp.complex] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [rule9,Defined,eval,Interp.complex,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℂ)*((j:ℂ)-(k:ℂ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega

theorem rule9_complex : rule9.Holds .complex := by
  intro env gs t hs
  exact (r4113c9_complex_empty env gs t hs.self_of_nhds).elim

theorem r4113c10_real_empty (env:String → ℝ) (gs : ∀ c ∈ rule10.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) rule10.body) : False := by
  have g := gs _ (show rule10.conditions[1]! ∈ rule10.conditions by simp [rule10])
  norm_num [rule10,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [rule10,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega

theorem rule10_real : rule10.Holds .real := by
  intro env gs t hs
  exact (r4113c10_real_empty env gs t hs.self_of_nhds).elim

theorem r4113c11_real_empty (env:String → ℝ) (gs : ∀ c ∈ rule11.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) rule11.body) : False := by
  have g := gs _ (show rule11.conditions[1]! ∈ rule11.conditions by simp [rule11])
  norm_num [rule11,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [rule11,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega

theorem rule11_real : rule11.Holds .real := by
  intro env gs t hs
  exact (r4113c11_real_empty env gs t hs.self_of_nhds).elim

theorem r4113c12_real_empty (env:String → ℝ) (gs : ∀ c ∈ rule12.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) rule12.body) : False := by
  have g := gs _ (show rule12.conditions[1]! ∈ rule12.conditions by simp [rule12])
  norm_num [rule12,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [rule12,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega

theorem rule12_real : rule12.Holds .real := by
  intro env gs t hs
  exact (r4113c12_real_empty env gs t hs.self_of_nhds).elim

theorem r4113c13_real_empty (env:String → ℝ) (gs : ∀ c ∈ rule13.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) rule13.body) : False := by
  have g := gs _ (show rule13.conditions[1]! ∈ rule13.conditions by simp [rule13])
  norm_num [rule13,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [rule13,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega

theorem rule13_real : rule13.Holds .real := by
  intro env gs t hs
  exact (r4113c13_real_empty env gs t hs.self_of_nhds).elim

end

section
attribute [local simp] _root_.OSR.Toolkit.lp51ElementaryTangent_intZ _root_.OSR.Toolkit.lp51ElementaryTangent_intTh _root_.OSR.Toolkit.lp51ElementaryTangent_intT _root_.OSR.Toolkit.lp51ElementaryTangent_intS _root_.OSR.Toolkit.lp51ElementaryTangent_intO _root_.OSR.Toolkit.lp51ElementaryTangent_intM6 _root_.OSR.Toolkit.lp51ElementaryTangent_intM4 _root_.OSR.Toolkit.lp51ElementaryTangent_intM3 _root_.OSR.Toolkit.lp51ElementaryTangent_intM2 _root_.OSR.Toolkit.lp51ElementaryTangent_intM1 _root_.OSR.Toolkit.lp51ElementaryTangent_intF _root_.OSR.Toolkit.lp51ElementaryTangent_cintZ _root_.OSR.Toolkit.lp51ElementaryTangent_cintTh _root_.OSR.Toolkit.lp51ElementaryTangent_cintT _root_.OSR.Toolkit.lp51ElementaryTangent_cintS _root_.OSR.Toolkit.lp51ElementaryTangent_cintO _root_.OSR.Toolkit.lp51ElementaryTangent_cintM6 _root_.OSR.Toolkit.lp51ElementaryTangent_cintM4 _root_.OSR.Toolkit.lp51ElementaryTangent_cintM3 _root_.OSR.Toolkit.lp51ElementaryTangent_cintM2 _root_.OSR.Toolkit.lp51ElementaryTangent_cintM1 _root_.OSR.Toolkit.lp51ElementaryTangent_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- Real parameters that exclude the extra sine pole on the original domain. -/
def rule23_nondegenerate : CRule := { rule23 with
  id := rule23.id ++ "_nondegenerate",conditions := rule23.conditions ++
    [.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0)),
     .or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))] }

theorem r4113c23_real_applies : ∃ env t, Toolkit.lp51ElementaryKernel_AdmitsNonzero Interp.real rule23 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "p" then 2 else if s = "b" then 0 else 1
  have hc : Real.cos (Real.pi/4)≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rule23,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · filter_upwards with z
    norm_num [rule23,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · norm_num [rule23,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]

theorem r4113c23Nondeg_real_applies : ∃ env t, Toolkit.lp51ElementaryKernel_AdmitsNonzero Interp.real rule23_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "p" then 2 else if s = "b" then 0 else 1
  have hc : Real.cos (Real.pi/4)≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rule23_nondegenerate,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · filter_upwards with z
    norm_num [rule23_nondegenerate,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]
  · norm_num [rule23_nondegenerate,rule23,env,Cond.Holds,Defined,eval,Interp.real,hc,hs]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule23_counterexample_real : ¬ rule23.Holds .real := by
  intro valid
  let env : String → ℝ := fun s=>if s="p" then 2 else if s="e" ∨ s="f" ∨ s="b" then 0 else 1
  have gs : ∀ c ∈ rule23.conditions++[],c.Holds .real env := by norm_num [rule23,env,Cond.Holds,Defined,eval,Interp.real]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) rule23.body := by
    filter_upwards with z
    norm_num [rule23,env,Defined,eval,Interp.real]
  simpa [env] using Toolkit.r4113c23_sine_necessary [] valid env gs 0 hs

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

theorem r4113c23_drop_frequency :
    ¬ AntiderivRecHolds .real "x" (rule23.conditions++
      [.or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))])
      rule23.body rule23.result rule23.integrals := by
  intro valid
  let env : String → ℝ := fun s=>if s="p" then 2 else if s="e" then Real.pi/4 else if s="b" then 0 else 1
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  have gs : ∀ c ∈ rule23.conditions++[.or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))],c.Holds .real env := by
    norm_num [rule23,env,Cond.Holds,Defined,eval,Interp.real,hs]
  have co : Continuous (fun z:ℝ=>Real.cos (Real.pi/4+z)) := Real.continuous_cos.comp (continuous_const.add continuous_id)
  have hc := co.continuousAt.eventually_ne (show Real.cos (Real.pi/4+-(Real.pi/4))≠0 by simp)
  have src : ∀ᶠ z in 𝓝 (-(Real.pi/4)),Defined .real (Function.update env "x" z) rule23.body := by
    filter_upwards [hc] with z h
    norm_num [rule23,env,Defined,eval,Interp.real,h]
  have bad := Toolkit.r4113c23_sine_necessary _ valid env gs _ src
  simp [env] at bad

theorem r4113c23_drop_initial_sine :
    ¬ AntiderivRecHolds .real "x" (rule23.conditions++
      [.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0))])
      rule23.body rule23.result rule23.integrals := by
  intro valid
  let env : String → ℝ := fun s=>if s="p" then 2 else if s="e" ∨ s="f" ∨ s="b" then 0 else 1
  have gs : ∀ c ∈ rule23.conditions++[.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0))],c.Holds .real env := by
    norm_num [rule23,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) rule23.body := by
    filter_upwards with z
    norm_num [rule23,env,Defined,eval,Interp.real]
  simpa [env] using Toolkit.r4113c23_sine_necessary _ valid env gs 0 src

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with a = 1, b = 1 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR1.r23_counterexample_real). -/
theorem rule1_counterexample_real : ¬ rule1.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule1.conditions rule1.body rule1.result rule1.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℝ) else if s = "b" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule1.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (1 : ℝ) else if s = "b" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule1, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx1.r23_counterexample_complex). -/
theorem rule1_counterexample_complex : ¬ rule1.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule1.conditions rule1.body rule1.result rule1.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else 0) (1 : ℂ) rule1.body (by simp [rule1, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp60Cx1_cx_sqrt_eq_zero, S4_1.lp60Cx1_cx_sqrt_one, S4_1.lp60Cx1_cx_sqrt_2, S4_1.lp60Cx1_cx_sqrt_inv_2, S4_1.lp60Cx1_cx_sqrt_3, S4_1.lp60Cx1_cx_sqrt_inv_3, S4_1.lp60Cx1_cx_sqrt_4, S4_1.lp60Cx1_cx_sqrt_inv_4, S4_1.lp60Cx1_cx_sqrt_5, S4_1.lp60Cx1_cx_sqrt_inv_5, S4_1.lp60Cx1_cx_sqrt_6, S4_1.lp60Cx1_cx_sqrt_inv_6, S4_1.lp60Cx1_cx_sqrt_7, S4_1.lp60Cx1_cx_sqrt_inv_7, S4_1.lp60Cx1_cx_sqrt_8, S4_1.lp60Cx1_cx_sqrt_inv_8, S4_1.lp60Cx1_cx_sqrt_9, S4_1.lp60Cx1_cx_sqrt_inv_9, S4_1.lp60Cx1_cx_sqrt_10, S4_1.lp60Cx1_cx_sqrt_inv_10, S4_1.lp60Cx1_cx_sqrt_11, S4_1.lp60Cx1_cx_sqrt_inv_11, S4_1.lp60Cx1_cx_sqrt_12, S4_1.lp60Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp60Cx1_cx_sqrt_eq_zero, S4_1.lp60Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp60Cx1_cx_sqrt_2, S4_1.lp60Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp60Cx1_cx_sqrt_3, S4_1.lp60Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp60Cx1_cx_sqrt_4, S4_1.lp60Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp60Cx1_cx_sqrt_5, S4_1.lp60Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp60Cx1_cx_sqrt_6, S4_1.lp60Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp60Cx1_cx_sqrt_7, S4_1.lp60Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp60Cx1_cx_sqrt_8, S4_1.lp60Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp60Cx1_cx_sqrt_9, S4_1.lp60Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp60Cx1_cx_sqrt_10, S4_1.lp60Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp60Cx1_cx_sqrt_11, S4_1.lp60Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp60Cx1_cx_sqrt_12, S4_1.lp60Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule1, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp60Cx1_cx_sqrt_eq_zero, S4_1.lp60Cx1_cx_sqrt_one, S4_1.lp60Cx1_cx_sqrt_2, S4_1.lp60Cx1_cx_sqrt_inv_2, S4_1.lp60Cx1_cx_sqrt_3, S4_1.lp60Cx1_cx_sqrt_inv_3, S4_1.lp60Cx1_cx_sqrt_4, S4_1.lp60Cx1_cx_sqrt_inv_4, S4_1.lp60Cx1_cx_sqrt_5, S4_1.lp60Cx1_cx_sqrt_inv_5, S4_1.lp60Cx1_cx_sqrt_6, S4_1.lp60Cx1_cx_sqrt_inv_6, S4_1.lp60Cx1_cx_sqrt_7, S4_1.lp60Cx1_cx_sqrt_inv_7, S4_1.lp60Cx1_cx_sqrt_8, S4_1.lp60Cx1_cx_sqrt_inv_8, S4_1.lp60Cx1_cx_sqrt_9, S4_1.lp60Cx1_cx_sqrt_inv_9, S4_1.lp60Cx1_cx_sqrt_10, S4_1.lp60Cx1_cx_sqrt_inv_10, S4_1.lp60Cx1_cx_sqrt_11, S4_1.lp60Cx1_cx_sqrt_inv_11, S4_1.lp60Cx1_cx_sqrt_12, S4_1.lp60Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp60Cx1_cx_sqrt_eq_zero, S4_1.lp60Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp60Cx1_cx_sqrt_2, S4_1.lp60Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp60Cx1_cx_sqrt_3, S4_1.lp60Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp60Cx1_cx_sqrt_4, S4_1.lp60Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp60Cx1_cx_sqrt_5, S4_1.lp60Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp60Cx1_cx_sqrt_6, S4_1.lp60Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp60Cx1_cx_sqrt_7, S4_1.lp60Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp60Cx1_cx_sqrt_8, S4_1.lp60Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp60Cx1_cx_sqrt_9, S4_1.lp60Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp60Cx1_cx_sqrt_10, S4_1.lp60Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp60Cx1_cx_sqrt_11, S4_1.lp60Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp60Cx1_cx_sqrt_12, S4_1.lp60Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule1.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule1, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp60Cx1_cx_sqrt_eq_zero, S4_1.lp60Cx1_cx_sqrt_one, S4_1.lp60Cx1_cx_sqrt_2, S4_1.lp60Cx1_cx_sqrt_inv_2, S4_1.lp60Cx1_cx_sqrt_3, S4_1.lp60Cx1_cx_sqrt_inv_3, S4_1.lp60Cx1_cx_sqrt_4, S4_1.lp60Cx1_cx_sqrt_inv_4, S4_1.lp60Cx1_cx_sqrt_5, S4_1.lp60Cx1_cx_sqrt_inv_5, S4_1.lp60Cx1_cx_sqrt_6, S4_1.lp60Cx1_cx_sqrt_inv_6, S4_1.lp60Cx1_cx_sqrt_7, S4_1.lp60Cx1_cx_sqrt_inv_7, S4_1.lp60Cx1_cx_sqrt_8, S4_1.lp60Cx1_cx_sqrt_inv_8, S4_1.lp60Cx1_cx_sqrt_9, S4_1.lp60Cx1_cx_sqrt_inv_9, S4_1.lp60Cx1_cx_sqrt_10, S4_1.lp60Cx1_cx_sqrt_inv_10, S4_1.lp60Cx1_cx_sqrt_11, S4_1.lp60Cx1_cx_sqrt_inv_11, S4_1.lp60Cx1_cx_sqrt_12, S4_1.lp60Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp60Cx1_cx_sqrt_eq_zero, S4_1.lp60Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp60Cx1_cx_sqrt_2, S4_1.lp60Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp60Cx1_cx_sqrt_3, S4_1.lp60Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp60Cx1_cx_sqrt_4, S4_1.lp60Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp60Cx1_cx_sqrt_5, S4_1.lp60Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp60Cx1_cx_sqrt_6, S4_1.lp60Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp60Cx1_cx_sqrt_7, S4_1.lp60Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp60Cx1_cx_sqrt_8, S4_1.lp60Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp60Cx1_cx_sqrt_9, S4_1.lp60Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp60Cx1_cx_sqrt_10, S4_1.lp60Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp60Cx1_cx_sqrt_11, S4_1.lp60Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp60Cx1_cx_sqrt_12, S4_1.lp60Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule1, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp60Cx1_cx_sqrt_eq_zero, S4_1.lp60Cx1_cx_sqrt_one, S4_1.lp60Cx1_cx_sqrt_2, S4_1.lp60Cx1_cx_sqrt_inv_2, S4_1.lp60Cx1_cx_sqrt_3, S4_1.lp60Cx1_cx_sqrt_inv_3, S4_1.lp60Cx1_cx_sqrt_4, S4_1.lp60Cx1_cx_sqrt_inv_4, S4_1.lp60Cx1_cx_sqrt_5, S4_1.lp60Cx1_cx_sqrt_inv_5, S4_1.lp60Cx1_cx_sqrt_6, S4_1.lp60Cx1_cx_sqrt_inv_6, S4_1.lp60Cx1_cx_sqrt_7, S4_1.lp60Cx1_cx_sqrt_inv_7, S4_1.lp60Cx1_cx_sqrt_8, S4_1.lp60Cx1_cx_sqrt_inv_8, S4_1.lp60Cx1_cx_sqrt_9, S4_1.lp60Cx1_cx_sqrt_inv_9, S4_1.lp60Cx1_cx_sqrt_10, S4_1.lp60Cx1_cx_sqrt_inv_10, S4_1.lp60Cx1_cx_sqrt_11, S4_1.lp60Cx1_cx_sqrt_inv_11, S4_1.lp60Cx1_cx_sqrt_12, S4_1.lp60Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp60Cx1_cx_sqrt_eq_zero, S4_1.lp60Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp60Cx1_cx_sqrt_2, S4_1.lp60Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp60Cx1_cx_sqrt_3, S4_1.lp60Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp60Cx1_cx_sqrt_4, S4_1.lp60Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp60Cx1_cx_sqrt_5, S4_1.lp60Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp60Cx1_cx_sqrt_6, S4_1.lp60Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp60Cx1_cx_sqrt_7, S4_1.lp60Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp60Cx1_cx_sqrt_8, S4_1.lp60Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp60Cx1_cx_sqrt_9, S4_1.lp60Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp60Cx1_cx_sqrt_10, S4_1.lp60Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp60Cx1_cx_sqrt_11, S4_1.lp60Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp60Cx1_cx_sqrt_12, S4_1.lp60Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx21.rubi4113r1x_counterexample_complex). -/
theorem rule1_listRule1_counterexample_complex : ¬ rule1_listRule1.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule1_listRule1.conditions rule1_listRule1.body rule1_listRule1.result rule1_listRule1.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else 0) (1 : ℂ) rule1_listRule1.body (by simp [rule1_listRule1, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp60Cx21_cx_sqrt_eq_zero, S4_1.lp60Cx21_cx_sqrt_one, S4_1.lp60Cx21_cx_sqrt_2, S4_1.lp60Cx21_cx_sqrt_inv_2, S4_1.lp60Cx21_cx_sqrt_3, S4_1.lp60Cx21_cx_sqrt_inv_3, S4_1.lp60Cx21_cx_sqrt_4, S4_1.lp60Cx21_cx_sqrt_inv_4, S4_1.lp60Cx21_cx_sqrt_5, S4_1.lp60Cx21_cx_sqrt_inv_5, S4_1.lp60Cx21_cx_sqrt_6, S4_1.lp60Cx21_cx_sqrt_inv_6, S4_1.lp60Cx21_cx_sqrt_7, S4_1.lp60Cx21_cx_sqrt_inv_7, S4_1.lp60Cx21_cx_sqrt_8, S4_1.lp60Cx21_cx_sqrt_inv_8, S4_1.lp60Cx21_cx_sqrt_9, S4_1.lp60Cx21_cx_sqrt_inv_9, S4_1.lp60Cx21_cx_sqrt_10, S4_1.lp60Cx21_cx_sqrt_inv_10, S4_1.lp60Cx21_cx_sqrt_11, S4_1.lp60Cx21_cx_sqrt_inv_11, S4_1.lp60Cx21_cx_sqrt_12, S4_1.lp60Cx21_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp60Cx21_cx_sqrt_eq_zero, S4_1.lp60Cx21_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp60Cx21_cx_sqrt_2, S4_1.lp60Cx21_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp60Cx21_cx_sqrt_3, S4_1.lp60Cx21_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp60Cx21_cx_sqrt_4, S4_1.lp60Cx21_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp60Cx21_cx_sqrt_5, S4_1.lp60Cx21_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp60Cx21_cx_sqrt_6, S4_1.lp60Cx21_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp60Cx21_cx_sqrt_7, S4_1.lp60Cx21_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp60Cx21_cx_sqrt_8, S4_1.lp60Cx21_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp60Cx21_cx_sqrt_9, S4_1.lp60Cx21_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp60Cx21_cx_sqrt_10, S4_1.lp60Cx21_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp60Cx21_cx_sqrt_11, S4_1.lp60Cx21_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp60Cx21_cx_sqrt_12, S4_1.lp60Cx21_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule1_listRule1, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp60Cx21_cx_sqrt_eq_zero, S4_1.lp60Cx21_cx_sqrt_one, S4_1.lp60Cx21_cx_sqrt_2, S4_1.lp60Cx21_cx_sqrt_inv_2, S4_1.lp60Cx21_cx_sqrt_3, S4_1.lp60Cx21_cx_sqrt_inv_3, S4_1.lp60Cx21_cx_sqrt_4, S4_1.lp60Cx21_cx_sqrt_inv_4, S4_1.lp60Cx21_cx_sqrt_5, S4_1.lp60Cx21_cx_sqrt_inv_5, S4_1.lp60Cx21_cx_sqrt_6, S4_1.lp60Cx21_cx_sqrt_inv_6, S4_1.lp60Cx21_cx_sqrt_7, S4_1.lp60Cx21_cx_sqrt_inv_7, S4_1.lp60Cx21_cx_sqrt_8, S4_1.lp60Cx21_cx_sqrt_inv_8, S4_1.lp60Cx21_cx_sqrt_9, S4_1.lp60Cx21_cx_sqrt_inv_9, S4_1.lp60Cx21_cx_sqrt_10, S4_1.lp60Cx21_cx_sqrt_inv_10, S4_1.lp60Cx21_cx_sqrt_11, S4_1.lp60Cx21_cx_sqrt_inv_11, S4_1.lp60Cx21_cx_sqrt_12, S4_1.lp60Cx21_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp60Cx21_cx_sqrt_eq_zero, S4_1.lp60Cx21_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp60Cx21_cx_sqrt_2, S4_1.lp60Cx21_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp60Cx21_cx_sqrt_3, S4_1.lp60Cx21_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp60Cx21_cx_sqrt_4, S4_1.lp60Cx21_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp60Cx21_cx_sqrt_5, S4_1.lp60Cx21_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp60Cx21_cx_sqrt_6, S4_1.lp60Cx21_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp60Cx21_cx_sqrt_7, S4_1.lp60Cx21_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp60Cx21_cx_sqrt_8, S4_1.lp60Cx21_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp60Cx21_cx_sqrt_9, S4_1.lp60Cx21_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp60Cx21_cx_sqrt_10, S4_1.lp60Cx21_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp60Cx21_cx_sqrt_11, S4_1.lp60Cx21_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp60Cx21_cx_sqrt_12, S4_1.lp60Cx21_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule1_listRule1.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (1 : ℂ) else if s = "b" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule1_listRule1, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp60Cx21_cx_sqrt_eq_zero, S4_1.lp60Cx21_cx_sqrt_one, S4_1.lp60Cx21_cx_sqrt_2, S4_1.lp60Cx21_cx_sqrt_inv_2, S4_1.lp60Cx21_cx_sqrt_3, S4_1.lp60Cx21_cx_sqrt_inv_3, S4_1.lp60Cx21_cx_sqrt_4, S4_1.lp60Cx21_cx_sqrt_inv_4, S4_1.lp60Cx21_cx_sqrt_5, S4_1.lp60Cx21_cx_sqrt_inv_5, S4_1.lp60Cx21_cx_sqrt_6, S4_1.lp60Cx21_cx_sqrt_inv_6, S4_1.lp60Cx21_cx_sqrt_7, S4_1.lp60Cx21_cx_sqrt_inv_7, S4_1.lp60Cx21_cx_sqrt_8, S4_1.lp60Cx21_cx_sqrt_inv_8, S4_1.lp60Cx21_cx_sqrt_9, S4_1.lp60Cx21_cx_sqrt_inv_9, S4_1.lp60Cx21_cx_sqrt_10, S4_1.lp60Cx21_cx_sqrt_inv_10, S4_1.lp60Cx21_cx_sqrt_11, S4_1.lp60Cx21_cx_sqrt_inv_11, S4_1.lp60Cx21_cx_sqrt_12, S4_1.lp60Cx21_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp60Cx21_cx_sqrt_eq_zero, S4_1.lp60Cx21_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp60Cx21_cx_sqrt_2, S4_1.lp60Cx21_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp60Cx21_cx_sqrt_3, S4_1.lp60Cx21_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp60Cx21_cx_sqrt_4, S4_1.lp60Cx21_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp60Cx21_cx_sqrt_5, S4_1.lp60Cx21_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp60Cx21_cx_sqrt_6, S4_1.lp60Cx21_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp60Cx21_cx_sqrt_7, S4_1.lp60Cx21_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp60Cx21_cx_sqrt_8, S4_1.lp60Cx21_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp60Cx21_cx_sqrt_9, S4_1.lp60Cx21_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp60Cx21_cx_sqrt_10, S4_1.lp60Cx21_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp60Cx21_cx_sqrt_11, S4_1.lp60Cx21_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp60Cx21_cx_sqrt_12, S4_1.lp60Cx21_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule1_listRule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule1_listRule1, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4_1.lp60Cx21_cx_sqrt_eq_zero, S4_1.lp60Cx21_cx_sqrt_one, S4_1.lp60Cx21_cx_sqrt_2, S4_1.lp60Cx21_cx_sqrt_inv_2, S4_1.lp60Cx21_cx_sqrt_3, S4_1.lp60Cx21_cx_sqrt_inv_3, S4_1.lp60Cx21_cx_sqrt_4, S4_1.lp60Cx21_cx_sqrt_inv_4, S4_1.lp60Cx21_cx_sqrt_5, S4_1.lp60Cx21_cx_sqrt_inv_5, S4_1.lp60Cx21_cx_sqrt_6, S4_1.lp60Cx21_cx_sqrt_inv_6, S4_1.lp60Cx21_cx_sqrt_7, S4_1.lp60Cx21_cx_sqrt_inv_7, S4_1.lp60Cx21_cx_sqrt_8, S4_1.lp60Cx21_cx_sqrt_inv_8, S4_1.lp60Cx21_cx_sqrt_9, S4_1.lp60Cx21_cx_sqrt_inv_9, S4_1.lp60Cx21_cx_sqrt_10, S4_1.lp60Cx21_cx_sqrt_inv_10, S4_1.lp60Cx21_cx_sqrt_11, S4_1.lp60Cx21_cx_sqrt_inv_11, S4_1.lp60Cx21_cx_sqrt_12, S4_1.lp60Cx21_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4_1.lp60Cx21_cx_sqrt_eq_zero, S4_1.lp60Cx21_cx_sqrt_one, cx_sin_one, cx_cos_one, S4_1.lp60Cx21_cx_sqrt_2, S4_1.lp60Cx21_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4_1.lp60Cx21_cx_sqrt_3, S4_1.lp60Cx21_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4_1.lp60Cx21_cx_sqrt_4, S4_1.lp60Cx21_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4_1.lp60Cx21_cx_sqrt_5, S4_1.lp60Cx21_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4_1.lp60Cx21_cx_sqrt_6, S4_1.lp60Cx21_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4_1.lp60Cx21_cx_sqrt_7, S4_1.lp60Cx21_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4_1.lp60Cx21_cx_sqrt_8, S4_1.lp60Cx21_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4_1.lp60Cx21_cx_sqrt_9, S4_1.lp60Cx21_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4_1.lp60Cx21_cx_sqrt_10, S4_1.lp60Cx21_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4_1.lp60Cx21_cx_sqrt_11, S4_1.lp60Cx21_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4_1.lp60Cx21_cx_sqrt_12, S4_1.lp60Cx21_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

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
attribute [local simp] _root_.OSR.Toolkit.realSourcesC_sin_one_pos _root_.OSR.Toolkit.realSourcesC_intAtP9 _root_.OSR.Toolkit.realSourcesC_intAtP8 _root_.OSR.Toolkit.realSourcesC_intAtP7 _root_.OSR.Toolkit.realSourcesC_intAtP6 _root_.OSR.Toolkit.realSourcesC_intAtP5 _root_.OSR.Toolkit.realSourcesC_intAtP4 _root_.OSR.Toolkit.realSourcesC_intAtP3 _root_.OSR.Toolkit.realSourcesC_intAtP2 _root_.OSR.Toolkit.realSourcesC_intAtP1 _root_.OSR.Toolkit.realSourcesC_intAtP0 _root_.OSR.Toolkit.realSourcesC_intAtN8 _root_.OSR.Toolkit.realSourcesC_intAtN7 _root_.OSR.Toolkit.realSourcesC_intAtN6 _root_.OSR.Toolkit.realSourcesC_intAtN5 _root_.OSR.Toolkit.realSourcesC_intAtN4 _root_.OSR.Toolkit.realSourcesC_intAtN3 _root_.OSR.Toolkit.realSourcesC_intAtN2 _root_.OSR.Toolkit.realSourcesC_intAtN1 _root_.OSR.Toolkit.realSourcesC_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.realSourcesC_sin_one_pos,_root_.OSR.Toolkit.realSourcesC_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

noncomputable def env_rubi_4_1_1_3_r25 (s : String) : ℝ := if s = "b" then 1 else if s = "e" then -(Real.pi / 6) else if s = "g" then -1 else 0

/-- counterexample: over ℝ, at x=1 with a=0, b=1, e=-pi/6, f=0, g=-1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The result is undefined (Lean theorem OSR.SourceChecks.rubi_4_1_1_3_r25_refuted_real). -/
theorem rule26_source_counterexample_real : ¬ rule26_source.Holds .real := by
  apply Toolkit.badRec rule26_source rfl env_rubi_4_1_1_3_r25 1
  · intro i hi
    simp only [rule26_source, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm rule26_source env_rubi_4_1_1_3_r25
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source rule26_source env_rubi_4_1_1_3_r25
  · intro Φ
    source_norm rule26_source env_rubi_4_1_1_3_r25

end

section
attribute [local simp] _root_.OSR.Toolkit.sourceTanPowers_readTwoReal _root_.OSR.Toolkit.sourceTanPowers_readTwoComplex _root_.OSR.Toolkit.sourceTanPowers_readNegOneReal _root_.OSR.Toolkit.sourceTanPowers_readNegOneComplex
open OSR OSR.Calculus Filter Topology

def amplitude : Cond := .or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))

def rule3_nondegenerate : CRule :=
  { rule3 with
    id := rule3.id ++ "_nondegenerate"
    conditions := rule3.conditions ++ [amplitude] }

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
attribute [local simp] _root_.OSR.Toolkit.sourceTanPowers_readTwoReal _root_.OSR.Toolkit.sourceTanPowers_readTwoComplex _root_.OSR.Toolkit.sourceTanPowers_readNegOneReal _root_.OSR.Toolkit.sourceTanPowers_readNegOneComplex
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

/-- counterexample: at m = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the integrand of the first integral in the result is not defined at x = 1 (Lean theorem rubi4113r3_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "m" then (1 : ℝ) else if s = "p" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule3, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule3, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule1_listRule1_counterexample_real : ¬ rule1_listRule1.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule1_listRule1.conditions rule1_listRule1.body rule1_listRule1.result rule1_listRule1.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (1 : ℝ) else if s = "b" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule1_listRule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule1_listRule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule1_listRule1.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (1 : ℝ) else if s = "b" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule1_listRule1, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule1_listRule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule1_listRule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

/-- counterexample: at a = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4113r24_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule25_counterexample_real : ¬ rule25.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule25.conditions rule25.body rule25.result rule25.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule25, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule25, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule25.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule25, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule25, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule25, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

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

/-- 4.1.1.3 #7 fails over `ℝ` at `f = 0`, `m = -1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule7_fractional_counterexample_real : ¬rule7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule7 h (by simp [rule7, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -1 / 2 else 1)
    (by real_defined [rule7, S4.halves, S4.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule7, h0, h0.ne', pow_pos h0 2, S4.halves, S4.rats])
  real_defined [rule7, S4.halves, S4.rats] at hΦ

/-- 4.1.1.3 #8 fails over `ℝ` at `f = 0`, `m = 5 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule8_fractional_counterexample_real : ¬rule8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule8 h (by simp [rule8, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 5 / 2 else 1)
    (by real_defined [rule8, S4.halves, S4.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule8, h0, h0.ne', pow_pos h0 2, S4.halves, S4.rats])
  real_defined [rule8, S4.halves, S4.rats] at hΦ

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

/-- 4.1.1.3 #2 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule2_fractional_counterexample_real : ¬rule2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule2 h (by simp [rule2, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [rule2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule2, h0, h0.ne', pow_pos h0 2])
  real_defined [rule2] at hΦ

/-- 4.1.1.3 #16 fails over `ℝ` at `f = 0`, `a = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule16_fractional_counterexample_real : ¬rule16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule16 h (by simp [rule16, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 else 1)
    (by real_defined [rule16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule16, h0, h0.ne', pow_pos h0 2])
  real_defined [rule16] at hΦ

/-- 4.1.1.3 #19 fails over `ℝ` at `f = 0`, `b = 3`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule19_fractional_counterexample_real : ¬rule19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule19 h (by simp [rule19, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 3 else if s = "m" then -3 else 1)
    (by real_defined [rule19])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule19, h0, h0.ne', pow_pos h0 2])
  real_defined [rule19] at hΦ

/-- 4.1.1.3 #20 fails over `ℝ` at `f = 0`, `b = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule21_fractional_counterexample_real : ¬rule21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule21 h (by simp [rule21, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 2 else 1)
    (by real_defined [rule21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule21, h0, h0.ne', pow_pos h0 2])
  real_defined [rule21] at hΦ

/-- 4.1.1.3 #21 fails over `ℝ` at `a = 0` and `f = 0`, `m = 4`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule22_fractional_counterexample_real : ¬rule22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule22 h (by simp [rule22, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then 4 else 1)
    (by real_defined [rule22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule22, h0, h0.ne', pow_pos h0 2])
  real_defined [rule22] at hΦ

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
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
  rubi4113r1xNondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi4113r1xNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig
    S4_1.complex_tri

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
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
  r4113c9_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  r4113c9_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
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
  r4113c12_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri S4_1.section4_1_1_real_ord

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  r4113c12_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri
    S4_1.section4_1_1_complex_ord

/-- 4.1.1.3 #13: splitting into two integrals. -/
theorem r4113c13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body
      rule13.result rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, -, -⟩ := hcs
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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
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
  r4113c13_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  r4113c13_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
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
  r4113c18_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  r4113c18_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri

/-- 4.1.1.3 #23: splitting into three integrals. -/
theorem r4113c23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body
      rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hl1, -, -⟩ := hcs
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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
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
  r4113c23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri S4_1.section4_1_1_real_ord

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  r4113c23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri
    S4_1.section4_1_1_complex_ord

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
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
  r4113c24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri S4_1.section4_1_1_real_ord

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex :=
  r4113c24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri
    S4_1.section4_1_1_complex_ord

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

end OSR.Rubi.S4_1_1_3
