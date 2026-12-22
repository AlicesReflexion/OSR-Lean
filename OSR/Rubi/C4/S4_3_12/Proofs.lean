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
public import OSR.Rubi.C1.S1_1_1_1.Proofs1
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

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def rule6_sourceNondegenerate : CRule := { rule6_source with
  id := "integration.source_4_3_12_r6_nondegenerate"
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 2) (Toolkit.Statements.Helpers.integrationRecovered_v "c")) (Toolkit.Statements.Helpers.integrationRecovered_v "d")) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b")) (Toolkit.Statements.Helpers.integrationRecovered_v "e"))) (Toolkit.Statements.Helpers.integrationRecovered_z 0))] ++ [.eq (.var "e") (.int 0)] }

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
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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

section

open OSR OSR.Calculus Filter Topology

/-- RUBI 4.3.12 #6 over ℂ: with a = -1 and the other parameters 1 the logarithm of the result jumps
at x = 0, where `sin (a + b x + c x ^ 2)` crosses the negative real axis. -/
theorem rule6_source_counterexample_complex : ¬ rule6_source.Holds .complex := by
  intro rule
  change AntiderivRecHolds Interp.complex "x" _ _ _ _ at rule
  let env : String → ℂ := fun s => if s = "a" then -1 else 1
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hre : Complex.sin (-1) = ((Real.sin (-1) : ℝ) : ℂ) := by push_cast; rfl
  have hs : Real.sin (-1) < 0 := by
    rw [Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])]
  have hu : HasStrictDerivAt (fun v : ℂ => Complex.sin (-1 + v + v ^ 2)) (Complex.cos (-1)) 0 := by
    have h1 : HasStrictDerivAt (fun v : ℂ => -1 + v + v ^ 2) 1 0 := by
      have h := ((hasStrictDerivAt_id (0 : ℂ)).const_add (-1)).add
        ((hasStrictDerivAt_id (0 : ℂ)).pow 2)
      exact h.congr_deriv (by simp)
    simpa using h1.csin
  have hcos : Complex.cos (-1) ≠ 0 := by
    have : Complex.cos (-1) = ((Real.cos (-1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Real.cos_neg]
    exact_mod_cast (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne'
  have h0 : Complex.sin (-1) ≠ 0 := by rw [hre]; exact_mod_cast hs.ne
  have hc := ((rule env (by
    norm_num [rule6_source, Cond.Holds, Defined, eval, Interp.complex, env]) 0 (by
      filter_upwards [hu.hasDerivAt.continuousAt.eventually_ne (y := 0) (by
        show Complex.sin (-1 + 0 + 0 ^ 2) ≠ 0
        rw [show (-1 + 0 + 0 ^ 2 : ℂ) = -1 by ring]; exact h0)] with w hw
      simpa [rule6_source, Defined, eval, Interp.complex, env, im, i2]
        using hw)).2 (fun _ x => Complex.cot (-1) * x) (by
      intro i hi
      simp only [rule6_source, List.mem_singleton] at hi
      subst hi
      simpa [eval, Interp.complex, env, im, i2] using
        (hasDerivAt_id (0 : ℂ)).const_mul (Complex.cot (-1)))).2.continuousAt
  refine OSR.Rubi.S1_1_1_1.cut_of_open_argument hu hcos ?_ ?_ ?_
  · show (Complex.sin (-1 + 0 + 0 ^ 2)).re < 0
    rw [show (-1 + 0 + 0 ^ 2 : ℂ) = -1 by ring, hre]; exact hs
  · show (Complex.sin (-1 + 0 + 0 ^ 2)).im = 0
    rw [show (-1 + 0 + 0 ^ 2 : ℂ) = -1 by ring, hre]; rfl
  · have h3 : ContinuousAt (fun v : ℂ => 2⁻¹ * (Complex.cot (-1) * v)) 0 := by fun_prop
    have h4 := (hc.sub h3).const_mul 2
    refine h4.congr (Eventually.of_forall fun v => ?_)
    norm_num [rule6_source, eval, recEnv, Interp.complex, env, im, i2]
    ring

end

end OSR.Rubi.S4_3_12
