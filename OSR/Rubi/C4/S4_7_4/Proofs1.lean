module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_7_4.Lemmas
public import OSR.Rubi.C4.S4_7_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.HeadSemantics
public import OSR.Rubi.C4.S4_7_4.Lemmas.DoubleAngle
public import OSR.Toolkit.BranchCutOpenMap
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_4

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
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option maxHeartbeats 850000

theorem rule1_source_real : rule1_source.Holds .real := by
  apply antideriv_open Calc.real rule1_source.body rule1_source.result
  intro env guards t _
  have g := guards _ (show rule1_source.conditions[0]! ∈ rule1_source.conditions by simp [rule1_source])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [rule1_source, Cond.Holds, Defined, eval, Interp.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rule1_source, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.cos_sub]
  rw [Real.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rule2_source_real : rule2_source.Holds .real := by
  apply antideriv_open Calc.real rule2_source.body rule2_source.result
  intro env guards t _
  have g := guards _ (show rule2_source.conditions[0]! ∈ rule2_source.conditions by simp [rule2_source])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [rule2_source, Cond.Holds, Defined, eval, Interp.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rule2_source, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.cos_sub]
  rw [Real.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rule3_source_real : rule3_source.Holds .real := by
  apply antideriv_open Calc.real rule3_source.body rule3_source.result
  intro env guards t _
  have g := guards _ (show rule3_source.conditions[0]! ∈ rule3_source.conditions by simp [rule3_source])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [rule3_source, Cond.Holds, Defined, eval, Interp.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rule3_source, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.sin_sub]
  rw [Real.sin_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rule1_source_complex : rule1_source.Holds .complex := by
  apply antideriv_open Calc.complex rule1_source.body rule1_source.result
  intro env guards t _
  have g := guards _ (show rule1_source.conditions[0]! ∈ rule1_source.conditions by simp [rule1_source])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [rule1_source, Cond.Holds, Defined, eval, Interp.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rule1_source, Defined, eval, Ok, d, Expr.varList, Calc.complex, Interp.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.cos_sub]
  rw [Complex.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rule2_source_complex : rule2_source.Holds .complex := by
  apply antideriv_open Calc.complex rule2_source.body rule2_source.result
  intro env guards t _
  have g := guards _ (show rule2_source.conditions[0]! ∈ rule2_source.conditions by simp [rule2_source])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [rule2_source, Cond.Holds, Defined, eval, Interp.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rule2_source, Defined, eval, Ok, d, Expr.varList, Calc.complex, Interp.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.cos_sub]
  rw [Complex.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rule3_source_complex : rule3_source.Holds .complex := by
  apply antideriv_open Calc.complex rule3_source.body rule3_source.result
  intro env guards t _
  have g := guards _ (show rule3_source.conditions[0]! ∈ rule3_source.conditions by simp [rule3_source])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  norm_num [rule3_source, Cond.Holds, Defined, eval, Interp.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rule3_source, Defined, eval, Ok, d, Expr.varList, Calc.complex, Interp.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.sin_sub]
  rw [Complex.sin_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def env (s : String) : ℝ := if s = "b" then 1 else if s = "d" then 2 else 0

theorem badLog : ¬ 0 < Real.cos Toolkit.witness + Real.sin Toolkit.witness + 1 := by
  rw [Toolkit.witness, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

theorem sourcePos : ∀ᶠ w in 𝓝 Toolkit.witness, 0 < Real.sin (2*w) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.eventually
    (lt_mem_nhds (show (0:ℝ) < Real.sin (2 * Toolkit.witness) by rw [Toolkit.sinTwo]; norm_num))

/-- counterexample: At x=5π/4 the input has sin(2x)=1 and is defined on a neighbourhood, while the logarithm in the proposed primitive has negative argument 1−√2. Every parameter environment satisfying the original guards reaches the same phase. -/
theorem rule24_source_counterexample_real : ¬ rule24_source.Holds .real := by
  apply not_antiderivHoldsUnder env Toolkit.witness
  · intro c hc
    simp only [rule24_source, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [env, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards [sourcePos] with w hw
    norm_num [rule24_source, Defined, eval, env, Interp.real, hw.le, hw, Real.sqrt_ne_zero'.2 hw]
  · norm_num [rule24_source, Defined, eval, env, Interp.real, Toolkit.sinTwo, badLog]

/-- counterexample: At x=5π/4 the input has sin(2x)=1 and is defined on a neighbourhood, while the logarithm in the proposed primitive has negative argument 1−√2. Every parameter environment satisfying the original guards reaches the same phase. -/
theorem rule25_source_counterexample_real : ¬ rule25_source.Holds .real := by
  apply not_antiderivHoldsUnder env Toolkit.witness
  · intro c hc
    simp only [rule25_source, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [env, Cond.Holds, Defined, eval, Interp.real]
  · filter_upwards [sourcePos] with w hw
    norm_num [rule25_source, Defined, eval, env, Interp.real, hw.le, hw, Real.sqrt_ne_zero'.2 hw]
  · norm_num [rule25_source, Defined, eval, env, Interp.real, Toolkit.sinTwo, badLog]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule4_real : rule4.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show rule4.conditions[0]! ∈ rule4.conditions by simp [rule4])
  have h2 := guards _ (show rule4.conditions[1]! ∈ rule4.conditions by simp [rule4])
  norm_num [rule4,Cond.Holds,Defined,eval,Interp.real] at h1 h2
  have ang := phase (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rule4, Defined, eval, Interp.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rule4.integrals[0]! ∈ rule4.integrals by simp [rule4])
    have d2 := hΦ _ (show rule4.integrals[1]! ∈ rule4.integrals by simp [rule4])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rule4,Defined,eval,Interp.real]
    · norm_num [rule4,eval,Interp.real,recEnv] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      convert (d1.const_mul (1/2)).add (d2.const_mul (1/2)) using 1
      ring

theorem rule5_real : rule5.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show rule5.conditions[0]! ∈ rule5.conditions by simp [rule5])
  have h2 := guards _ (show rule5.conditions[1]! ∈ rule5.conditions by simp [rule5])
  norm_num [rule5,Cond.Holds,Defined,eval,Interp.real] at h1 h2
  have ang := phase (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rule5, Defined, eval, Interp.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rule5.integrals[0]! ∈ rule5.integrals by simp [rule5])
    have d2 := hΦ _ (show rule5.integrals[1]! ∈ rule5.integrals by simp [rule5])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rule5,Defined,eval,Interp.real]
    · norm_num [rule5,eval,Interp.real,recEnv] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      have eq := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      all_goals first
        | (solve | ring)
        | cases hp : intValue? (env "p") with
          | none => simp [hp] <;> ring
          | some p =>
            try simp only [hp]
            linear_combination (env "g" * Real.sin (env "c" + env "d" * t)) ^ p * eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_7_4_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_4_7_4_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.pow (.var "e") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .int (.var "p"),
    .ne (.pow (.var "e") (.var "p")) (.int 0)]
  priority := 12912
  description := "RUBI 4.7.4 #6"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:6" "4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m#6"

/-- integration.rubi_4_7_4_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_4_7_4_r7_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.pow (.var "f") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.var "p")))))]
  independent := ["a", "b", "c", "d", "f", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .int (.var "p"),
    .ne (.pow (.var "f") (.var "p")) (.int 0)]
  priority := 12681
  description := "RUBI 4.7.4 #7"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:7" "4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m#7"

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Real.sin (env "c" + env "d" * w) = 2 * Real.sin (env "a" + env "b" * w) *
      Real.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Real.sin_two_mul]
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hW0 : (l < 0 → env "e" ≠ 0) ∧ env "e" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "e") (.var "p")) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, hkp] at h
    tauto
  obtain ⟨hle, hel⟩ := hW0
  have emp : intValue? (env "m" + env "p") = some (m + l) :=
    (intValue?_eq _ _).2 (by
      rw [(intValue?_eq _ _).1 hkm, (intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → env "e" * Real.cos (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hCw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Real.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (m + l < 0 → env "e" * Real.cos (env "a" + env "b" * w) ≠ 0) ∧
        (l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (show m < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hCw h1
        · exact mul_ne_zero (hle h1) (hc0 h1)
      · exact hs0 h
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, Interp.real, hkp, emp]
    tauto
  · filter_upwards with w
    simp [rule6_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp] at *
    tauto
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * Real.cos (env "a" + env "b" * t)) ^ (m + l) *
        (Real.sin (env "a" + env "b" * t)) ^ l) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkp, emp]
    have hfun : (fun w => eval Interp.real (recEnv env (rule6_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule6_nondegenerate.result) = fun w => (2 : ℝ) ^ l * (env "e" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule6_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule6_nondegenerate.body =
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ l := by
      simp [rule6_nondegenerate, eval, Interp.real, hkm, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hC0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Real.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Real.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eC : (env "e" * Real.cos (env "a" + env "b" * t)) ^ (m + l) =
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ m *
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "e" * Real.cos (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ m < 0 := fun hm => hC0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hc0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hle hl)
            · exact h)
        omega
      · left; exact h0
    rw [eC, hZ t]
    simp only [mul_zpow]
    field_simp

theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
    rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Complex.sin (env "c" + env "d" * w) = 2 * Complex.sin (env "a" + env "b" * w) *
      Complex.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Complex.sin_two_mul]
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm, hkp] at h
  have hW0 : (l < 0 → env "e" ≠ 0) ∧ env "e" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "e") (.var "p")) (.int 0)) (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, hkp] at h
    tauto
  obtain ⟨hle, hel⟩ := hW0
  have emp : intValue? (env "m" + env "p") = some (m + l) :=
    (intValue?_eq _ _).2 (by
      rw [(intValue?_eq _ _).1 hkm, (intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → env "e" * Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.complex, hkm, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hCw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Complex.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (m + l < 0 → env "e" * Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
        (l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (show m < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hCw h1
        · exact mul_ne_zero (hle h1) (hc0 h1)
      · exact hs0 h
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, Interp.complex, hkp, emp]
    tauto
  · filter_upwards with w
    simp [rule6_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp] at *
    tauto
  · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * Complex.cos (env "a" + env "b" * t)) ^ (m + l) *
        (Complex.sin (env "a" + env "b" * t)) ^ l) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkp, emp]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule6_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule6_nondegenerate.result) = fun w => (2 : ℂ) ^ l * (env "e" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule6_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule6_nondegenerate.body =
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ m *
        (Complex.sin (env "c" + env "d" * t)) ^ l := by
      simp [rule6_nondegenerate, eval, Interp.complex, hkm, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hC0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Complex.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Complex.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eC : (env "e" * Complex.cos (env "a" + env "b" * t)) ^ (m + l) =
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ m *
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "e" * Complex.cos (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ m < 0 := fun hm => hC0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hc0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hle hl)
            · exact h)
        omega
      · left; exact h0
    rw [eC, hZ t]
    simp only [mul_zpow]
    field_simp

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
    rule7_nondegenerate.result rule7_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Real.sin (env "c" + env "d" * w) = 2 * Real.sin (env "a" + env "b" * w) *
      Real.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Real.sin_two_mul]
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkn] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkn, hkp] at h
  have hW0 : (l < 0 → env "f" ≠ 0) ∧ env "f" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "f") (.var "p")) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, hkp] at h
    tauto
  obtain ⟨hlf, hfl⟩ := hW0
  have enp : intValue? (env "n" + env "p") = some (k + l) :=
    (intValue?_eq _ _).2 (by
      rw [(intValue?_eq _ _).1 hkn, (intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule7_nondegenerate.body →
      (k < 0 → env "f" * Real.sin (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkn, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hSw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Real.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (l < 0 → Real.cos (env "a" + env "b" * w) ≠ 0) ∧
        (k + l < 0 → env "f" * Real.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hc0 h
      · rcases (show k < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hSw h1
        · exact mul_ne_zero (hlf h1) (hs0 h1)
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, Interp.real, hkp, enp]
    tauto
  · filter_upwards with w
    simp [rule7_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp] at *
    tauto
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((Real.cos (env "a" + env "b" * t)) ^ l *
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ (k + l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkp, enp]
    have hfun : (fun w => eval Interp.real (recEnv env (rule7_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule7_nondegenerate.result) = fun w => (2 : ℝ) ^ l * (env "f" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule7_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule7_nondegenerate.body =
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ k *
        (Real.sin (env "c" + env "d" * t)) ^ l := by
      simp [rule7_nondegenerate, eval, Interp.real, hkn, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hS0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Real.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Real.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eS : (env "f" * Real.sin (env "a" + env "b" * t)) ^ (k + l) =
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ k *
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "f" * Real.sin (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ k < 0 := fun hm => hS0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hs0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hlf hl)
            · exact h)
        omega
      · left; exact h0
    rw [eS, hZ t]
    simp only [mul_zpow]
    field_simp

theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
    rule7_nondegenerate.result rule7_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Complex.sin (env "c" + env "d" * w) = 2 * Complex.sin (env "a" + env "b" * w) *
      Complex.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Complex.sin_two_mul]
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkn] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkn, hkp] at h
  have hW0 : (l < 0 → env "f" ≠ 0) ∧ env "f" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "f") (.var "p")) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, hkp] at h
    tauto
  obtain ⟨hlf, hfl⟩ := hW0
  have enp : intValue? (env "n" + env "p") = some (k + l) :=
    (intValue?_eq _ _).2 (by
      rw [(intValue?_eq _ _).1 hkn, (intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule7_nondegenerate.body →
      (k < 0 → env "f" * Complex.sin (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkn, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hSw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Complex.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (l < 0 → Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
        (k + l < 0 → env "f" * Complex.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hc0 h
      · rcases (show k < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hSw h1
        · exact mul_ne_zero (hlf h1) (hs0 h1)
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, Interp.complex, hkp, enp]
    tauto
  · filter_upwards with w
    simp [rule7_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp] at *
    tauto
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((Complex.cos (env "a" + env "b" * t)) ^ l *
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ (k + l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkp, enp]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule7_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule7_nondegenerate.result) = fun w => (2 : ℂ) ^ l * (env "f" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule7_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule7_nondegenerate.body =
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ k *
        (Complex.sin (env "c" + env "d" * t)) ^ l := by
      simp [rule7_nondegenerate, eval, Interp.complex, hkn, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hS0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Complex.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Complex.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eS : (env "f" * Complex.sin (env "a" + env "b" * t)) ^ (k + l) =
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ k *
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "f" * Complex.sin (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ k < 0 := fun hm => hS0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hs0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hlf hl)
            · exact h)
        omega
      · left; exact h0
    rw [eS, hZ t]
    simp only [mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.7.4 #10: the derivative of the stated result. -/
theorem rule10_fractional_real : rule10.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule10.conditions
    rule10.body rule10.result
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_powDefined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hc, ⟨hb, hd⟩, hp, hm⟩ := hcs
  have b0 := Toolkit.base_ne_zero_of_neg_one_power id hb
  obtain rfl : d = 2 * b := by
    field_simp at hd
    linarith
  obtain rfl : c = 2 * a := by
    have h : b * (c - 2 * a) = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 h).resolve_left b0]
  have hV : ∀ᶠ x in 𝓝 t, 0 < g * Real.sin (2 * a + 2 * b * x) := by
    filter_upwards [h2] with x h
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exact absurd ((Interp.real.toInt?_eq _ _).2 hk) (hp k)
  have v0 := hV.self_of_nhds
  have g0 : g ≠ 0 := left_ne_zero_of_mul v0.ne'
  have m0 : m ≠ 0 := by
    rintro rfl
    exact hp (-1) ((Interp.real.toInt?_eq _ _).2 (by push_cast; linarith))
  have hu := h1.self_of_nhds
  have u0 : e * Real.cos (a + b * t) ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have f0 := right_ne_zero_of_mul u0
  have e0 := left_ne_zero_of_mul u0
  have l1 : HasDerivAt (fun v => a + b * v) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  have l2 : HasDerivAt (fun v => 2 * a + 2 * b * v) (2 * b) t :=
    (((hasDerivAt_id t).const_mul (2 * b)).const_add (2 * a)).congr_deriv (mul_one _)
  have d1 := PowerCalc.real.hasDerivAt_comp' (f := fun v => e * Real.cos (a + b * v)) hu
    (l1.cos.const_mul e)
  have d2 := PowerCalc.real.hasDerivAt_comp'
    (f := fun v => g * Real.sin (2 * a + 2 * b * v)) (p := p + 1) (Or.inl v0) (l2.sin.const_mul g)
  refine ⟨⟨⟨h1, hV.mono fun x h => Or.inl h⟩, Or.inl ⟨⟨b0, g0⟩, m0⟩⟩, ?_⟩
  refine ((d1.fun_mul d2).mul_const _).fun_neg.congr_deriv ?_
  rw [PowerCalc.real.pow_add_one p v0.ne']
  have hp' : p + 1 = -m / 2 := by linarith
  have hs : Real.sin (2 * a + 2 * b * t) = 2 * Real.sin (a + b * t) * Real.cos (a + b * t) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hk : Real.cos (2 * a + 2 * b * t) = Real.cos (a + b * t) ^ 2 - Real.sin (a + b * t) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (a + b * t)
  rw [hp']
  change -((_ * PowerExt.real.pow (e * Real.cos (a + b * t)) m * _ / _ * _ + _) * _) =
    PowerExt.real.pow (e * Real.cos (a + b * t)) m *
      PowerExt.real.pow (g * Real.sin (2 * a + 2 * b * t)) p
  have hw := right_ne_zero_of_mul v0.ne'
  generalize PowerExt.real.pow (e * Real.cos (a + b * t)) m = A
  generalize PowerExt.real.pow (g * Real.sin (2 * a + 2 * b * t)) p = B
  rw [hs] at hw
  rw [hs, hk]
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have c0 := right_ne_zero_of_mul hw
  generalize Real.sin (a + b * t) = s at *
  generalize Real.cos (a + b * t) = k at *
  field_simp
  linear_combination A * B * h1

/-- 4.7.4 #11: the derivative of the stated result. -/
theorem rule11_fractional_real : rule11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule11.conditions
    rule11.body rule11.result
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_powDefined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hc, ⟨hb, hd⟩, hp, hm⟩ := hcs
  have b0 := Toolkit.base_ne_zero_of_neg_one_power id hb
  obtain rfl : d = 2 * b := by
    field_simp at hd
    linarith
  obtain rfl : c = 2 * a := by
    have h : b * (c - 2 * a) = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 h).resolve_left b0]
  have hV : ∀ᶠ x in 𝓝 t, 0 < g * Real.sin (2 * a + 2 * b * x) := by
    filter_upwards [h2] with x h
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exact absurd ((Interp.real.toInt?_eq _ _).2 hk) (hp k)
  have v0 := hV.self_of_nhds
  have g0 : g ≠ 0 := left_ne_zero_of_mul v0.ne'
  have m0 : m ≠ 0 := by
    rintro rfl
    exact hp (-1) ((Interp.real.toInt?_eq _ _).2 (by push_cast; linarith))
  have hu := h1.self_of_nhds
  have u0 : e * Real.sin (a + b * t) ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have f0 := right_ne_zero_of_mul u0
  have e0 := left_ne_zero_of_mul u0
  have l1 : HasDerivAt (fun v => a + b * v) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  have l2 : HasDerivAt (fun v => 2 * a + 2 * b * v) (2 * b) t :=
    (((hasDerivAt_id t).const_mul (2 * b)).const_add (2 * a)).congr_deriv (mul_one _)
  have d1 := PowerCalc.real.hasDerivAt_comp' (f := fun v => e * Real.sin (a + b * v)) hu
    (l1.sin.const_mul e)
  have d2 := PowerCalc.real.hasDerivAt_comp'
    (f := fun v => g * Real.sin (2 * a + 2 * b * v)) (p := p + 1) (Or.inl v0) (l2.sin.const_mul g)
  refine ⟨⟨⟨h1, hV.mono fun x h => Or.inl h⟩, Or.inl ⟨⟨b0, g0⟩, m0⟩⟩, ?_⟩
  refine ((d1.fun_mul d2).mul_const _).congr_deriv ?_
  rw [PowerCalc.real.pow_add_one p v0.ne']
  have hp' : p + 1 = -m / 2 := by linarith
  have hs : Real.sin (2 * a + 2 * b * t) = 2 * Real.sin (a + b * t) * Real.cos (a + b * t) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hk : Real.cos (2 * a + 2 * b * t) = Real.cos (a + b * t) ^ 2 - Real.sin (a + b * t) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (a + b * t)
  rw [hp']
  change (_ * PowerExt.real.pow (e * Real.sin (a + b * t)) m * _ / _ * _ + _) * _ =
    PowerExt.real.pow (e * Real.sin (a + b * t)) m *
      PowerExt.real.pow (g * Real.sin (2 * a + 2 * b * t)) p
  have hw := right_ne_zero_of_mul v0.ne'
  generalize PowerExt.real.pow (e * Real.sin (a + b * t)) m = A
  generalize PowerExt.real.pow (g * Real.sin (2 * a + 2 * b * t)) p = B
  rw [hs] at hw
  rw [hs, hk]
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have c0 := right_ne_zero_of_mul hw
  generalize Real.sin (a + b * t) = s at *
  generalize Real.cos (a + b * t) = k at *
  field_simp
  linear_combination A * B * h1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #6: a double angle, with an integer power of `sin (c + d x)`. -/
theorem rubi474r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result
      rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, he, hep⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hd : d = 2 * b := by
    field_simp at he2
    linear_combination he2
  subst hd
  have hc : c = 2 * a := mul_left_cancel₀ hn1 (by linear_combination he1)
  subst hc
  have hs (x : 𝕜) : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) :=
    (fc.double _ (a + b * x) (by ring)).2
  simp only [hs] at hb2 ⊢
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * x)) k :=
    hb2.mono fun x h => K.int_defined _ k (by have := K.ne_zero _ _ h; grind)
  refine ⟨⟨hb1.mono fun x h => K.shift_defined _ _ k h, hd1⟩, fun Φ h1 =>
    ⟨⟨K.int_defined _ _ two_ne_zero, he, Or.inl hep⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi474r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi474r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.7.4 #7: a double angle, with an integer power of `sin (c + d x)`. -/
theorem rubi474r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body rule7_nondegenerate.result
      rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, he, hep⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hd : d = 2 * b := by
    field_simp at he2
    linear_combination he2
  subst hd
  have hc : c = 2 * a := mul_left_cancel₀ hn1 (by linear_combination he1)
  subst hc
  have hs (x : 𝕜) : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) :=
    (fc.double _ (a + b * x) (by ring)).2
  simp only [hs] at hb2 ⊢
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * x)) k :=
    hb2.mono fun x h => K.int_defined _ k (by have := K.ne_zero _ _ h; grind)
  refine ⟨⟨hd1, hb1.mono fun x h => K.shift_defined _ _ k h⟩, fun Φ h1 =>
    ⟨⟨K.int_defined _ _ two_ne_zero, he, Or.inl hep⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi474r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi474r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #12: lowering `m` by 4 and raising `p` by 2. -/
theorem rubi474r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord2.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * I.cos (a + b * v)) hd3.self_of_nhds
    ((chain (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => g * I.sin (c + d * v)) hd4.self_of_nhds
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + (-4)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + (-4)) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W4 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi474r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi474r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one
    Toolkit.complex_ne_of_two_lt_or_lt_neg_two

/-- 4.7.4 #13: lowering `m` by 4 and raising `p` by 2. -/
theorem rubi474r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord2.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * I.sin (a + b * v)) hd3.self_of_nhds
    ((chain (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => g * I.sin (c + d * v)) hd4.self_of_nhds
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.sin (a + b * t)) (m + (-4)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + (-4)) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W4 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule13_fractional_real : rule13.HoldsF .real :=
  rubi474r13_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  rubi474r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one
    Toolkit.complex_ne_of_two_lt_or_lt_neg_two

/-- 4.7.4 #14: lowering `m` by 2 and raising `p` by 2. -/
theorem rubi474r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, hn2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e * I.cos (a + b * v)) hba.self_of_nhds
    ((chain (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => g * I.sin (c + d * v))
    hd3.self_of_nhds ((chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W3 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc7 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p + 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi474r14_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi474r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.7.4 #15: lowering `m` by 2 and raising `p` by 2. -/
theorem rubi474r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, hn2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * I.sin (a + b * v)) hba.self_of_nhds
    ((chain (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => g * I.sin (c + d * v))
    hd3.self_of_nhds ((chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W3 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc7 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p + 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi474r15_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi474r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.7.4 #16: lowering `m` by 2. -/
theorem rubi474r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule16.conditions
      rule16.body rule16.result
      rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hi1, hi2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * I.cos (a + b * v)) hd1.self_of_nhds
    ((chain (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => g * I.sin (c + d * v)) hd2.self_of_nhds
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p = w1 at *
  field_simp
  subst hw1
  grind

theorem rule16_fractional_real : rule16.HoldsF .real :=
  rubi474r16_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rubi474r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.7.4 #17: lowering `m` by 2. -/
theorem rubi474r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hi1, hi2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * I.sin (a + b * v)) hd1.self_of_nhds
    ((chain (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => g * I.sin (c + d * v)) hd2.self_of_nhds
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p = w1 at *
  field_simp
  subst hw1
  grind

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rubi474r17_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rubi474r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.7.4 #18: raising `m` by 2. -/
theorem rubi474r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hn3, hi1, hi2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬e ^ 2 = 0 := by grind
  have hg3 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * I.cos (a + b * v)) hba.self_of_nhds
    ((chain (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => g * I.sin (c + d * v))
    hd2.self_of_nhds ((chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + 2) = P.pow (e * I.cos (a + b * t)) m *
    (e * I.cos (a + b * t)) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + 2) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W3 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p + 2 = w1 at *
  generalize hw2 : m + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rubi474r18_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rubi474r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.7.4 #19: raising `m` by 2. -/
theorem rubi474r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hn3, hi1, hi2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬e ^ 2 = 0 := by grind
  have hg3 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e * I.sin (a + b * v)) hba.self_of_nhds
    ((chain (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => g * I.sin (c + d * v))
    hd2.self_of_nhds ((chain (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * I.sin (a + b * t)) (m + 2) = P.pow (e * I.sin (a + b * t)) m *
    (e * I.sin (a + b * t)) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + 2) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W3 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p + 2 = w1 at *
  generalize hw2 : m + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rubi474r19_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi474r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.7.4 #20: lowering `p` by 1. -/
theorem rubi474r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (op : OrdPos I) (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule20.conditions
      rule20.body rule20.result
      rule20.integrals := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, ho1, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by exact op.odd_ne _ ho1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => g * I.sin (c + d * v)) hba.self_of_nhds
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : 2 * p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rubi474r20_holdsF Interp.real PowerExt.real PowerCalc.real OrdPos.real FunCalc.real OrdCalc.real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rubi474r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdPos.complex
    FunCalc.complex OrdCalc.complex

/-- 4.7.4 #21: lowering `p` by 1. -/
theorem rubi474r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (op : OrdPos I) (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env hcs t hF
  simp [rule21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, ho1, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by exact op.odd_ne _ ho1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => g * I.sin (c + d * v)) hba.self_of_nhds
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : 2 * p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rubi474r21_holdsF Interp.real PowerExt.real PowerCalc.real OrdPos.real FunCalc.real OrdCalc.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rubi474r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdPos.complex
    FunCalc.complex OrdCalc.complex

/-- 4.7.4 #22: raising `p` by 1. -/
theorem rubi474r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((chain (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => g * I.sin (c + d * v)) hd1.self_of_nhds
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rubi474r22_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  rubi474r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.7.4 #23: raising `p` by 1. -/
theorem rubi474r23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule23.conditions
      rule23.body rule23.result
      rule23.integrals := by
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => g * I.sin (c + d * v)) hd1.self_of_nhds
    ((chain (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule23_fractional_real : rule23.HoldsF .real :=
  rubi474r23_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule23_fractional_complex : rule23.HoldsF .complex :=
  rubi474r23_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule8`, for ℝ and ℂ. -/
theorem rule8_antideriv [CharZero 𝕜] (L : Laws I P) :
    AntiderivHoldsUnderF I P "x" rule8.conditions rule8.body rule8.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  simp only [rule8] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := double_angle h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have h3 : P.powDefined (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) :=
    by simpa using L.pow.shift_defined _ _ (-2) hF.self_of_nhds.1
  obtain ⟨-, hD⟩ := hasDerivAt_pow_mul_pow L (hasDerivAt_mul_cos L.fn (env "e") (env "a") (env "b") t)
    (hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) h3 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  have hq : P.pow (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) * (env "e" * I.cos (env "a" + env "b" * t)) ^ 2 =
      P.pow (env "e" * I.cos (env "a" + env "b" * t)) (env "m") := by
    have := L.pow.pow_add_int (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) 2 x0
    rw [← zpow_natCast, Nat.cast_ofNat, ← this]
    congr 1
    push_cast
    ring
  refine ⟨_, _, ((hD.const_mul (env "e" ^ 2)).mul_const (2 * env "b" * env "g" * (env "p" + 1))⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := double_angle_values L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)
    rw [← hq]
    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD hq h3
    generalize P.pow (env "e" * I.cos (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * ((env "p" + 1) * h6 + s ^ 2 * hm)
  · exact ⟨⟨by simpa using L.pow.shift_defined _ _ (-2) hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) g0) p0⟩

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_antideriv Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_antideriv Laws.complex

/-- `rule9`, for ℝ and ℂ. -/
theorem rule9_antideriv [CharZero 𝕜] (L : Laws I P) :
    AntiderivHoldsUnderF I P "x" rule9.conditions rule9.body rule9.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  simp only [rule9] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := double_angle h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have h3 : P.powDefined (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) :=
    by simpa using L.pow.shift_defined _ _ (-2) hF.self_of_nhds.1
  obtain ⟨-, hD⟩ := hasDerivAt_pow_mul_pow L (hasDerivAt_mul_sin L.fn (env "e") (env "a") (env "b") t)
    (hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) h3 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  have hq : P.pow (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) * (env "e" * I.sin (env "a" + env "b" * t)) ^ 2 =
      P.pow (env "e" * I.sin (env "a" + env "b" * t)) (env "m") := by
    have := L.pow.pow_add_int (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) 2 x0
    rw [← zpow_natCast, Nat.cast_ofNat, ← this]
    congr 1
    push_cast
    ring
  refine ⟨_, _, ((hD.const_mul (-1 * env "e" ^ 2)).mul_const (2 * env "b" * env "g" * (env "p" + 1))⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := double_angle_values L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)
    rw [← hq]
    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD hq h3
    generalize P.pow (env "e" * I.sin (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * (k ^ 2 * hm - (env "p" + 1) * h6)
  · exact ⟨⟨by simpa using L.pow.shift_defined _ _ (-2) hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) g0) p0⟩

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_antideriv Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_antideriv Laws.complex

/-- `rule10`, for ℝ and ℂ. -/
theorem rule10_antideriv [CharZero 𝕜] (L : Laws I P) :
    AntiderivHoldsUnderF I P "x" rule10.conditions rule10.body rule10.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  simp only [rule10] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm⟩ := hc
  obtain ⟨b0, hc, hd⟩ := double_angle h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have m0 : env "m" ≠ 0 := fun h => p0 (mul_left_cancel₀ (two_ne_zero (α := 𝕜)) (by linear_combination hm - h))
  obtain ⟨-, hD⟩ := hasDerivAt_pow_mul_pow L (hasDerivAt_mul_cos L.fn (env "e") (env "a") (env "b") t)
    (hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) hF.self_of_nhds.1 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  refine ⟨_, _, ((hD.const_mul (-1)).mul_const (env "b" * env "g" * env "m")⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := double_angle_values L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)

    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD
    generalize P.pow (env "e" * I.cos (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * (1 - 2 * s ^ 2) * hm
  · exact ⟨⟨hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero b0 g0) m0⟩

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_antideriv Laws.complex

/-- `rule11`, for ℝ and ℂ. -/
theorem rule11_antideriv [CharZero 𝕜] (L : Laws I P) :
    AntiderivHoldsUnderF I P "x" rule11.conditions rule11.body rule11.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  simp only [rule11] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm⟩ := hc
  obtain ⟨b0, hc, hd⟩ := double_angle h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have m0 : env "m" ≠ 0 := fun h => p0 (mul_left_cancel₀ (two_ne_zero (α := 𝕜)) (by linear_combination hm - h))
  obtain ⟨-, hD⟩ := hasDerivAt_pow_mul_pow L (hasDerivAt_mul_sin L.fn (env "e") (env "a") (env "b") t)
    (hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) hF.self_of_nhds.1 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  refine ⟨_, _, (hD.mul_const (env "b" * env "g" * env "m")⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := double_angle_values L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)

    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD
    generalize P.pow (env "e" * I.sin (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination -A * B * ((1 - 2 * s ^ 2) * hm + 2 * env "m" * h6)
  · exact ⟨⟨hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero b0 g0) m0⟩

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_antideriv Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The point `x = arccos(3/5) + π`, where `cos x = -3/5` and `sin x = -4/5`. -/
def thirdQuadrant : ℝ := Real.arccos (3 / 5) + Real.pi

theorem thirdQuadrant_cos : Complex.cos (thirdQuadrant : ℂ) = -(3 / 5) := by
  rw [← Complex.ofReal_cos, thirdQuadrant, Real.cos_add_pi, Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

theorem thirdQuadrant_sin : Complex.sin (thirdQuadrant : ℂ) = -(4 / 5) := by
  rw [← Complex.ofReal_sin, thirdQuadrant, Real.sin_add_pi, Real.sin_arccos,
    show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem thirdQuadrant_double : Complex.sin (2 * (thirdQuadrant : ℂ)) = ((24 / 25 : ℝ) : ℂ) := by
  rw [Complex.sin_two_mul, thirdQuadrant_cos, thirdQuadrant_sin]
  norm_num

theorem sqrt_ofReal {r : ℝ} (h : 0 ≤ r) : FnC.sqrt (r : ℂ) = ((√r : ℝ) : ℂ) := by
  rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num

/-- `ln(cos x + sin x + √sin 2x)` jumps at that point. -/
theorem thirdQuadrant_jump {f : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0) (hf : ContinuousAt f (thirdQuadrant : ℂ)) :
    ¬ ContinuousAt (fun v => f v + k * Complex.log (Complex.cos v + Complex.sin v + FnC.sqrt (Complex.sin (2 * v))))
      (thirdQuadrant : ℂ) := by
  intro h
  have hS : Complex.sin (2 * (thirdQuadrant : ℂ)) ∈ Complex.slitPlane := by
    rw [thirdQuadrant_double, Complex.ofReal_mem_slitPlane]
    norm_num
  have h1 : HasStrictDerivAt FnC.sqrt (2⁻¹ * (FnC.sqrt (Complex.sin (2 * (thirdQuadrant : ℂ))))⁻¹)
      (Complex.sin (2 * (thirdQuadrant : ℂ))) := by
    have h2 := (hasStrictDerivAt_id (Complex.sin (2 * (thirdQuadrant : ℂ)))).cpow_const (c := 2⁻¹) hS
    have h3 := InvCalc.complex.root _ ⟨intValue?_two_complex, Or.inl hS⟩ (Complex.slitPlane_ne_zero hS)
    exact h2.congr_deriv (h2.hasDerivAt.unique h3)
  have h2 : HasStrictDerivAt (fun v : ℂ => Complex.sin (2 * v)) (Complex.cos (2 * (thirdQuadrant : ℂ)) * 2) (thirdQuadrant : ℂ) :=
    (Complex.hasStrictDerivAt_sin _).comp _ (((hasStrictDerivAt_id _).const_mul 2).congr_deriv (mul_one _))
  have h3 := ((Complex.hasStrictDerivAt_cos (thirdQuadrant : ℂ)).fun_add (Complex.hasStrictDerivAt_sin (thirdQuadrant : ℂ))).fun_add
    (h1.comp (thirdQuadrant : ℂ) h2)
  have r0 : (0 : ℝ) < √(24 / 25) := Real.sqrt_pos.2 (by norm_num)
  have r1 : √(24 / 25 : ℝ) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  have e : Complex.cos (thirdQuadrant : ℂ) + Complex.sin (thirdQuadrant : ℂ) + FnC.sqrt (Complex.sin (2 * (thirdQuadrant : ℂ))) =
      ((√(24 / 25) - 7 / 5 : ℝ) : ℂ) := by
    rw [thirdQuadrant_double, sqrt_ofReal (by norm_num), thirdQuadrant_cos, thirdQuadrant_sin]
    push_cast
    ring
  refine OSR.Rubi.S1_1_1_1.cut_of_open_argument h3 ?_ ?_ ?_ ?_
  · rw [Complex.cos_two_mul, thirdQuadrant_double, sqrt_ofReal (by norm_num), thirdQuadrant_cos, thirdQuadrant_sin]
    have : (√(24 / 25 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    have h5 : (√(24 / 25 : ℝ) : ℂ) ≠ ((7 / 5 : ℝ) : ℂ) := by exact_mod_cast (by linarith : √(24 / 25 : ℝ) ≠ 7 / 5)
    intro h6
    field_simp at h6
    apply h5
    push_cast
    linear_combination h6 / 5
  · change (Complex.cos _ + Complex.sin _ + FnC.sqrt (Complex.sin (2 * _))).re < 0
    rw [e, Complex.ofReal_re]
    linarith
  · change (Complex.cos _ + Complex.sin _ + FnC.sqrt (Complex.sin (2 * _))).im = 0
    rw [e, Complex.ofReal_im]
  · refine ((h.sub hf).const_mul k⁻¹).congr (.of_forall fun v => ?_)
    simp only [Pi.sub_apply, add_sub_cancel_left, Function.comp_apply]
    field_simp

/-- `b = 1`, `d = 2`, `a = c = 0`. -/
def complexEnv (s : String) : ℂ := if s = "b" then 1 else if s = "d" then 2 else 0

theorem complexEnv_near : ∀ᶠ v : ℂ in 𝓝 (thirdQuadrant : ℂ), Complex.sin (2 * v) ∈ Complex.slitPlane :=
  (by fun_prop : ContinuousAt (fun v : ℂ => Complex.sin (2 * v)) _).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
    rw [thirdQuadrant_double, Complex.ofReal_mem_slitPlane]
    norm_num))

theorem arcsin_continuous : ContinuousAt (fun v : ℂ => FnC.arcsin (Complex.cos v + -Complex.sin v)) (thirdQuadrant : ℂ) := by
  have h : 1 - (Complex.cos (thirdQuadrant : ℂ) + -Complex.sin (thirdQuadrant : ℂ)) ^ 2 ∈ Complex.slitPlane := by
    rw [thirdQuadrant_cos, thirdQuadrant_sin, show (1 : ℂ) - (-(3 / 5) + - -(4 / 5)) ^ 2 = ((24 / 25 : ℝ) : ℂ) by norm_num,
      Complex.ofReal_mem_slitPlane]
    norm_num
  exact ContinuousAt.comp (f := fun v : ℂ => Complex.cos v + -Complex.sin v) (g := FnC.arcsin)
    (InvCalc.complex.arcsin _ h (Complex.slitPlane_ne_zero h)).continuousAt (by fun_prop)

/-- counterexample: at a = c = 0, b = 1, d = 2, x = arccos(3/5) + π, the result jumps, because
cos x + sin x + √sin 2x = √(24/25) - 7/5 < 0 is on the branch cut of the logarithm. -/
theorem rule24_source_counterexample_complex : ¬ rule24_source.Holds .complex := by
  intro h
  have h1 := (h complexEnv (by
    intro c hc
    simp only [rule24_source, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [complexEnv, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex]) (thirdQuadrant : ℂ)
    (complexEnv_near.mono fun v hv => by
      have h0 := (EllipticRoot.complex .none).root_ne ⟨intValue?_two_complex, Or.inl hv⟩ (Complex.slitPlane_ne_zero hv)
      replace h0 : FnC.sqrt (Complex.sin (2 * v)) ≠ 0 := h0
      simp [rule24_source, complexEnv, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, hv, h0])).2.continuousAt
  refine thirdQuadrant_jump (k := 2⁻¹) (f := fun v => -2⁻¹ * FnC.arcsin (Complex.cos v + -Complex.sin v)) (by norm_num)
    (arcsin_continuous.const_mul _) (h1.congr (.of_forall fun v => ?_))
  simp [rule24_source, complexEnv, eval, Interp.complex, intValue?_neg_one_complex]
  ring

/-- counterexample: at a = c = 0, b = 1, d = 2, x = arccos(3/5) + π, the result jumps, because
cos x + sin x + √sin 2x = √(24/25) - 7/5 < 0 is on the branch cut of the logarithm. -/
theorem rule25_source_counterexample_complex : ¬ rule25_source.Holds .complex := by
  intro h
  have h1 := (h complexEnv (by
    intro c hc
    simp only [rule25_source, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [complexEnv, Cond.Holds, Defined, eval, Interp.complex, intValue?_neg_one_complex]) (thirdQuadrant : ℂ)
    (complexEnv_near.mono fun v hv => by
      have h0 := (EllipticRoot.complex .none).root_ne ⟨intValue?_two_complex, Or.inl hv⟩ (Complex.slitPlane_ne_zero hv)
      replace h0 : FnC.sqrt (Complex.sin (2 * v)) ≠ 0 := h0
      simp [rule25_source, complexEnv, Defined, eval, Interp.complex, intValue?_neg_one_complex, intValue?_two_complex, hv, h0])).2.continuousAt
  refine thirdQuadrant_jump (k := -2⁻¹) (f := fun v => -2⁻¹ * FnC.arcsin (Complex.cos v + -Complex.sin v)) (by norm_num)
    (arcsin_continuous.const_mul _) (h1.congr (.of_forall fun v => ?_))
  simp [rule25_source, complexEnv, eval, Interp.complex, intValue?_neg_one_complex]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem arcsin_defined {E : Ext ℂ} {a b t : ℂ} (h : (offLog E).rootDefined ((offLog E).sin (2 * a + 2 * b * t)) 2)
    (h0 : (offLog E).sin (2 * a + 2 * b * t) ≠ 0) :
    (offLog E).fnDefined .arcsin ((offLog E).cos (a + b * t) + -1 * (offLog E).sin (a + b * t)) := by
  have e : 1 - ((offLog E).cos (a + b * t) + -1 * (offLog E).sin (a + b * t)) ^ 2 = (offLog E).sin (2 * a + 2 * b * t) := by
    rw [(double_angle_values (Laws.offLog E).fn a b t).1]
    linear_combination -(Laws.offLog E).fn.sq (a + b * t)
  change 1 - ((offLog E).cos (a + b * t) + -1 * (offLog E).sin (a + b * t)) ^ 2 ∈ Complex.slitPlane
  rw [e]
  exact h.2.resolve_right h0

/-- `rule24_source` over ℂ with a change: the points where cos u + sin u + √sin(c + d x) is a real number ≤ 0,
u = a + b x, are left out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rule24_source_off_cut_nondegenerate : CRule := {rule24_source with
  id := rule24_source.id ++ "_off_cut_nondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))]}

/-- The heads `rule24_source_off_cut_nondegenerate` uses. -/
def rule24_source_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule24_source_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule24_source_off_cut_nondegenerate.conditions rule24_source_off_cut_nondegenerate.body
    rule24_source_off_cut_nondegenerate.offCutComplex :=
  cutThin_of_varies fun env hc t hF e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have L := Laws.complexWith E
    replace hc := L.conds hc
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    simp only [rule24_source_off_cut_nondegenerate, rule24_source, Toolkit.Statements.Helpers.integrationRecovered_add, Toolkit.Statements.Helpers.integrationRecovered_mul, Toolkit.Statements.Helpers.integrationRecovered_pow, Toolkit.Statements.Helpers.integrationRecovered_root, Toolkit.Statements.Helpers.integrationRecovered_v, Toolkit.Statements.Helpers.integrationRecovered_z] at hc hF
    read_rule at hc hF
    obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
    obtain ⟨b0, hc, hd⟩ := double_angle h1 h2
    rw [hc, hd] at hF
    refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, fun v => env "b" * ((Interp.complex.withExt E).cos (env "a" + env "b" * v) -
      (Interp.complex.withExt E).sin (env "a" + env "b" * v)) *
      ((Interp.complex.withExt E).root ((Interp.complex.withExt E).sin (2 * env "a" + 2 * env "b" * v)) 2)⁻¹ *
      ((Interp.complex.withExt E).cos (env "a" + env "b" * v) + (Interp.complex.withExt E).sin (env "a" + env "b" * v) +
        (Interp.complex.withExt E).root ((Interp.complex.withExt E).sin (2 * env "a" + 2 * env "b" * v)) 2), ?_⟩
    · read_rule
      rw [hc, hd]
      exact hv.1
    · filter_upwards [hF.filter_mono nhdsWithin_le_nhds, cos_sub_sin_isolated (a := env "a") L.fn b0] with v hv h3
      obtain ⟨h4, h5⟩ := hasDerivAt_cos_add_sin_add_root L (invCalc_complexWith E) hv.1 hv.2
      simp only [(L.read _ _).1]
      read_rule
      rw [hc, hd]
      exact ⟨h5, mul_ne_zero (mul_ne_zero (mul_ne_zero b0 h3) (inv_ne_zero hv.2)) h4⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule24_source_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule24_source_off_cut_nondegenerate.heads rule24_source_off_cut_nondegenerate .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule24_source_off_cut_nondegenerate.heads])
    (fun E _ => rule24_source_thin E) fun E _ env hc t hF => ?_
  simp only [rule24_source_off_cut_nondegenerate, rule24_source, Toolkit.Statements.Helpers.integrationRecovered_add, Toolkit.Statements.Helpers.integrationRecovered_mul, Toolkit.Statements.Helpers.integrationRecovered_pow, Toolkit.Statements.Helpers.integrationRecovered_root, Toolkit.Statements.Helpers.integrationRecovered_v, Toolkit.Statements.Helpers.integrationRecovered_z,
    forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := double_angle h1 h2
  rw [hc, hd] at hF ⊢
  have L := Laws.offLog E
  have ic : InvCalc (offLog E) := invCalc_offLog E
  have d0 : 2 * env "b" ≠ 0 := mul_ne_zero two_ne_zero b0
  obtain ⟨⟨h3, h4⟩, h5⟩ := hF.self_of_nhds
  have h6 := L.of_root_ne h3 h4
  obtain ⟨h7, h8⟩ := hasDerivAt_cos_add_sin_add_root L ic h3 h4
  refine ⟨_, _, (((hasDerivAt_arcsin_difference L.fn ic (arcsin_defined h3 h6) h6).const_mul (-1)).mul_const (2 * env "b")⁻¹).fun_add
    (((LogOn.offLog E).comp h8 h5).mul_const (2 * env "b")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · generalize (offLog E).root ((offLog E).sin (2 * env "a" + 2 * env "b" * t)) 2 = r at *
    generalize (offLog E).sin (env "a" + env "b" * t) = s at *
    generalize (offLog E).cos (env "a" + env "b" * t) = k at *
    field_simp
    ring
  · exact ⟨⟨arcsin_defined hv.1.1 (L.of_root_ne hv.1.1 hv.1.2), d0⟩, ⟨hv.1.1, hv.2⟩, d0⟩

/-- `rule25_source` over ℂ with a change: the points where cos u + sin u + √sin(c + d x) is a real number ≤ 0,
u = a + b x, are left out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rule25_source_off_cut_nondegenerate : CRule := {rule25_source with
  id := rule25_source.id ++ "_off_cut_nondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))]}

/-- The heads `rule25_source_off_cut_nondegenerate` uses. -/
def rule25_source_off_cut_nondegenerate.heads : List OSR.HeadSem := []

theorem rule25_source_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule25_source_off_cut_nondegenerate.conditions rule25_source_off_cut_nondegenerate.body
    rule25_source_off_cut_nondegenerate.offCutComplex :=
  cutThin_of_varies fun env hc t hF e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have L := Laws.complexWith E
    replace hc := L.conds hc
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    simp only [rule25_source_off_cut_nondegenerate, rule25_source, Toolkit.Statements.Helpers.integrationRecovered_add, Toolkit.Statements.Helpers.integrationRecovered_mul, Toolkit.Statements.Helpers.integrationRecovered_pow, Toolkit.Statements.Helpers.integrationRecovered_root, Toolkit.Statements.Helpers.integrationRecovered_v, Toolkit.Statements.Helpers.integrationRecovered_z] at hc hF
    read_rule at hc hF
    obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
    obtain ⟨b0, hc, hd⟩ := double_angle h1 h2
    rw [hc, hd] at hF
    refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, fun v => env "b" * ((Interp.complex.withExt E).cos (env "a" + env "b" * v) -
      (Interp.complex.withExt E).sin (env "a" + env "b" * v)) *
      ((Interp.complex.withExt E).root ((Interp.complex.withExt E).sin (2 * env "a" + 2 * env "b" * v)) 2)⁻¹ *
      ((Interp.complex.withExt E).cos (env "a" + env "b" * v) + (Interp.complex.withExt E).sin (env "a" + env "b" * v) +
        (Interp.complex.withExt E).root ((Interp.complex.withExt E).sin (2 * env "a" + 2 * env "b" * v)) 2), ?_⟩
    · read_rule
      rw [hc, hd]
      exact hv.1
    · filter_upwards [hF.filter_mono nhdsWithin_le_nhds, cos_sub_sin_isolated (a := env "a") L.fn b0] with v hv h3
      obtain ⟨h4, h5⟩ := hasDerivAt_cos_add_sin_add_root L (invCalc_complexWith E) hv.1 hv.2
      simp only [(L.read _ _).1]
      read_rule
      rw [hc, hd]
      exact ⟨h5, mul_ne_zero (mul_ne_zero (mul_ne_zero b0 h3) (inv_ne_zero hv.2)) h4⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule25_source_off_cut_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule25_source_off_cut_nondegenerate.heads rule25_source_off_cut_nondegenerate .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule25_source_off_cut_nondegenerate.heads])
    (fun E _ => rule25_source_thin E) fun E _ env hc t hF => ?_
  simp only [rule25_source_off_cut_nondegenerate, rule25_source, Toolkit.Statements.Helpers.integrationRecovered_add, Toolkit.Statements.Helpers.integrationRecovered_mul, Toolkit.Statements.Helpers.integrationRecovered_pow, Toolkit.Statements.Helpers.integrationRecovered_root, Toolkit.Statements.Helpers.integrationRecovered_v, Toolkit.Statements.Helpers.integrationRecovered_z,
    forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := double_angle h1 h2
  rw [hc, hd] at hF ⊢
  have L := Laws.offLog E
  have ic : InvCalc (offLog E) := invCalc_offLog E
  have d0 : 2 * env "b" ≠ 0 := mul_ne_zero two_ne_zero b0
  obtain ⟨⟨h3, h4⟩, h5⟩ := hF.self_of_nhds
  have h6 := L.of_root_ne h3 h4
  obtain ⟨h7, h8⟩ := hasDerivAt_cos_add_sin_add_root L ic h3 h4
  refine ⟨_, _, (((hasDerivAt_arcsin_difference L.fn ic (arcsin_defined h3 h6) h6).const_mul (-1)).mul_const (2 * env "b")⁻¹).fun_add
    ((((LogOn.offLog E).comp h8 h5).const_mul (-1)).mul_const (2 * env "b")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · generalize (offLog E).root ((offLog E).sin (2 * env "a" + 2 * env "b" * t)) 2 = r at *
    generalize (offLog E).sin (env "a" + env "b" * t) = s at *
    generalize (offLog E).cos (env "a" + env "b" * t) = k at *
    field_simp
    ring
  · exact ⟨⟨arcsin_defined hv.1.1 (L.of_root_ne hv.1.1 hv.1.2), d0⟩, ⟨hv.1.1, hv.2⟩, d0⟩

end

end OSR.Rubi.S4_7_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_7_4.rule6_complex : OSR.Rubi.S4_7_4.rule6.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_4.rule6_nondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_4.rule6, OSR.Rubi.S4_7_4.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_7_4.rule6])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule6])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule6])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, OSR.Interp.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_4.rule6_nondegenerate_complex

theorem OSR.Rubi.S4_7_4.rule6_fractional_complex : OSR.Rubi.S4_7_4.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_4.rule6_nondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_4.rule6, OSR.Rubi.S4_7_4.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_7_4.rule6])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule6])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule6])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, OSR.Interp.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_4.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_4.rule6_fractional_real : OSR.Rubi.S4_7_4.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_4.rule6_nondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_4.rule6, OSR.Rubi.S4_7_4.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_7_4.rule6])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule6])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule6])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, OSR.Interp.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_4.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_4.rule6_real : OSR.Rubi.S4_7_4.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_4.rule6_nondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_4.rule6, OSR.Rubi.S4_7_4.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_7_4.rule6])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule6])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule6])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, OSR.Interp.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_4.rule6_nondegenerate_real

theorem OSR.Rubi.S4_7_4.rule7_complex : OSR.Rubi.S4_7_4.rule7.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_7_4.rule7_nondegenerate) rfl [(.ne (.pow (.var "f") (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_4.rule7, OSR.Rubi.S4_7_4.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_7_4.rule7])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule7])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule7])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, OSR.Interp.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_4.rule7_nondegenerate_complex

theorem OSR.Rubi.S4_7_4.rule7_fractional_complex : OSR.Rubi.S4_7_4.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_7_4.rule7_nondegenerate) rfl [(.ne (.pow (.var "f") (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_4.rule7, OSR.Rubi.S4_7_4.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_7_4.rule7])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule7])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule7])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, OSR.Interp.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_7_4.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_7_4.rule7_fractional_real : OSR.Rubi.S4_7_4.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_4.rule7_nondegenerate) rfl [(.ne (.pow (.var "f") (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_4.rule7, OSR.Rubi.S4_7_4.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_7_4.rule7])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule7])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule7])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, OSR.Interp.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_4.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_4.rule7_real : OSR.Rubi.S4_7_4.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_4.rule7_nondegenerate) rfl [(.ne (.pow (.var "f") (.var "p")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_4.rule7, OSR.Rubi.S4_7_4.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S4_7_4.rule7])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule7])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S4_7_4.rule7])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, OSR.Interp.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_4.rule7_nondegenerate_real
