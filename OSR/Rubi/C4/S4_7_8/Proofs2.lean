module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2_1_2.Proofs6
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.C4.S4_7_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_8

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
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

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
       all_goals first | (apply _root_.OSR.Rubi.S1_2_1_2.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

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
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem hs : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

theorem nzA : Toolkit.A≠0 := mul_ne_zero (inv_ne_zero (by norm_num)) Complex.I_ne_zero

theorem toCosh (y : ℂ) : Complex.cos (Toolkit.A*(-1)*y) = Complex.cosh (2⁻¹*y) := by
  rw [←Complex.cos_mul_I,←Complex.cos_neg (2⁻¹*y*Complex.I)]
  congr 1; dsimp [Toolkit.A]; ring

theorem toSinh (y : ℂ) : Complex.sin (Toolkit.A*(-1)*y) = -(Complex.sinh (2⁻¹*y)*Complex.I) := by
  rw [←Complex.sin_mul_I,←Complex.sin_neg]
  congr 1; dsimp [Toolkit.A]; ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_4_7_8_r47 with NeQ[Multiply[a, n], 0]; NeQ[n, 0] (numerically checked) -/
def rule51_nondegenerate : CRule where
  id := "integration.rubi_4_7_8_r47_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9014
  description := "rubi_4_7_8_r47 with NeQ[Multiply[a, n], 0]; NeQ[n, 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:47" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#47"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- counterexample: The source is defined near −1, where the principal logarithm in the primitive jumps. A linear residual primitive preserves the jump. -/
theorem rule51_nondegenerate_counterexample_complex : ¬ rule51_nondegenerate.Holds .complex := by
  let env : String → ℂ := fun s => if s="a" then Toolkit.A else if s="b" then (Real.exp 1 : ℝ) else if s="n" then 1 else 0
  let H := rule51_nondegenerate.integrals[0]!.2
  let B := eval Interp.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*B
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rule51_nondegenerate.conditions, g.Holds Interp.complex env := by
    norm_num [rule51_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,env,nzA]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z≠0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env "x" z) rule51_nondegenerate.body := by
    filter_upwards [near] with w hw
    norm_num [rule51_nondegenerate,env,Defined,eval,Interp.complex,hw,he]
  have slopes : ∀ i ∈ rule51_nondegenerate.integrals, HasDerivAt (Φ i.1) (eval Interp.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rule51_nondegenerate,List.mem_singleton] at hi
    subst i
    simpa [Φ,B,H,rule51_nondegenerate] using ((hasDerivAt_id' (-1:ℂ)).mul_const B)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := -Complex.cos (Toolkit.A*p.1*(1+p.2))*Toolkit.A⁻¹-p.1*B
  have rep : (fun w : ℂ => eval Interp.complex (recEnv env (rule51_nondegenerate.integrals.map Prod.fst) Φ "x" w) rule51_nondegenerate.result) =ᶠ[𝓝 (-1:ℂ)] fun w => P (w,Complex.log w) := by
    filter_upwards [near] with w hw
    have ml : Complex.log (Complex.exp 1*w)=1+Complex.log w := by simpa using Complex.log_ofReal_mul (Real.exp_pos 1) hw
    norm_num [P,rule51_nondegenerate,eval,recEnv,Φ,Interp.complex,env,sub_eq_add_neg,ml]
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) (hc.congr rep)
  dsimp only [P] at eq
  have cinv := inv_ne_zero nzA
  simp only [toCosh] at eq
  simp only [mul_add,mul_one,mul_neg,Complex.cosh_add,Complex.cosh_neg,Complex.sinh_neg,hs,Toolkit.complex_cosh_half_pi_mul_I,mul_zero,zero_add] at eq
  have s0 : Complex.sinh (2:ℂ)⁻¹ ≠ 0 := by
    have hh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<2⁻¹)).ne'
    have lift : ((Real.sinh (2:ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh
    simpa [Complex.ofReal_sinh] using lift
  apply mul_ne_zero (mul_ne_zero s0 Complex.I_ne_zero) cinv
  linear_combination (-1/2:ℂ)*eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_4_7_8_r48 with NeQ[Multiply[a, n], 0]; NeQ[n, 0] (numerically checked) -/
def rule52_nondegenerate : CRule where
  id := "integration.rubi_4_7_8_r48_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9119
  description := "rubi_4_7_8_r48 with NeQ[Multiply[a, n], 0]; NeQ[n, 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:48" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#48"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- counterexample: The source is defined near −1, where the principal logarithm in the primitive jumps. A linear residual primitive preserves the jump. -/
theorem rule52_nondegenerate_counterexample_complex : ¬ rule52_nondegenerate.Holds .complex := by
  let env : String → ℂ := fun s => if s="a" then Toolkit.A else if s="b" then (1:ℂ) else if s="n" then 1 else 0
  let H := rule52_nondegenerate.integrals[0]!.2
  let B := eval Interp.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*B
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rule52_nondegenerate.conditions, g.Holds Interp.complex env := by
    norm_num [rule52_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,env,nzA]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z≠0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env "x" z) rule52_nondegenerate.body := by
    filter_upwards [near] with w hw
    norm_num [rule52_nondegenerate,env,Defined,eval,Interp.complex,hw,he]
  have slopes : ∀ i ∈ rule52_nondegenerate.integrals, HasDerivAt (Φ i.1) (eval Interp.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rule52_nondegenerate,List.mem_singleton] at hi
    subst i
    simpa [Φ,B,H,rule52_nondegenerate] using ((hasDerivAt_id' (-1:ℂ)).mul_const B)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.sin (Toolkit.A*p.1*p.2)*Toolkit.A⁻¹-p.1*B
  have rep : (fun w : ℂ => eval Interp.complex (recEnv env (rule52_nondegenerate.integrals.map Prod.fst) Φ "x" w) rule52_nondegenerate.result) =ᶠ[𝓝 (-1:ℂ)] fun w => P (w,Complex.log w) := by
    filter_upwards [near] with w hw
    norm_num [P,rule52_nondegenerate,eval,recEnv,Φ,Interp.complex,env,sub_eq_add_neg]
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) (hc.congr rep)
  dsimp only [P] at eq
  have cinv := inv_ne_zero nzA
  simp only [toSinh] at eq
  simp only [mul_neg,Complex.sinh_neg,hs,neg_mul,neg_neg,Complex.I_mul_I] at eq
  apply cinv
  linear_combination (1/2:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Lp37LogBoundary Filter Topology

noncomputable def lp37TrigCosXLog_env (name : String) : ℂ := if name = "a" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ cos(a x log(b x)) log(b x), when a ≠ 0 -/
def rule50_cosXLogTimesLogNondegenerate : CRule where
  id := "integration.cos_x_log_times_log_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", .app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 9136
  description := "∫ cos(a x log(b x)) log(b x), when a ≠ 0"
  provenance := Toolkit.Helpers.integrationRec95_migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:46" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#46"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Lp37LogBoundary Filter Topology

/-- counterexample: At z = −1 the logarithm has limiting values ±iπ. With a = i/2 the sine term in the result takes opposite values ±1 before division by a. The affine residual chosen with the prescribed derivative is continuous and vanishes at the witness, so the proposed result is discontinuous. -/
theorem rule50_cosXLogTimesLogNondegenerate_counterexample_complex : ¬ rule50_cosXLogTimesLogNondegenerate.Holds .complex := by
  apply badRec rule50_cosXLogTimesLogNondegenerate rfl lp37TrigCosXLog_env
  · simp [rule50_cosXLogTimesLogNondegenerate]
  · norm_num [rule50_cosXLogTimesLogNondegenerate, Cond.Holds, Defined, eval, Interp.complex, lp37TrigCosXLog_env, Complex.I_ne_zero]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
    norm_num [rule50_cosXLogTimesLogNondegenerate, Defined, eval, Interp.complex, lp37TrigCosXLog_env, hz]
  · intro k hc
    let P (p : ℂ × ℂ) := Complex.sin (Complex.I / 2 * p.1 * p.2) * (Complex.I / 2)⁻¹ + -((p.1+1)*k "I1")
    have hp : ContinuousAt (fun z => P (z, Complex.log z)) (-1) := by
      simpa [rule50_cosXLogTimesLogNondegenerate, eval, recEnv, Interp.complex, lp37TrigCosXLog_env, P] using hc
    have eq := _root_.OSR.Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hp
    have up : Complex.I/2 * (-1:ℂ) * ((Real.pi:ℂ)*Complex.I) = (Real.pi:ℂ)/2 := by
      linear_combination (-((Real.pi:ℂ)/2)) * Complex.I_sq
    have dn : Complex.I/2 * (-1:ℂ) * (-((Real.pi:ℂ)*Complex.I)) = -((Real.pi:ℂ)/2) := by rw [mul_neg, up]
    dsimp only [P] at eq
    rw [up,dn] at eq
    norm_num [Complex.sin_pi_div_two, Complex.I_ne_zero] at eq
    apply Complex.I_ne_zero
    linear_combination (-1/4:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Lp37LogBoundary Filter Topology

noncomputable def lp37TrigSinXLog_env (name : String) : ℂ :=
  if name = "a" then 1 / 2 else (Real.exp Real.pi : ℝ)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ sin(a x log(b x)) log(b x), when a ≠ 0 -/
def rule49_sinXLogTimesLogNondegenerate : CRule where
  id := "integration.sin_x_log_times_log_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", .app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 9135
  description := "∫ sin(a x log(b x)) log(b x), when a ≠ 0"
  provenance := Toolkit.Helpers.integrationRec95_migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:45" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#45"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Lp37LogBoundary Filter Topology

/-- counterexample: At z = −1 the two limiting logarithms of exp(π) z are π ± iπ. With a = 1/2 the cosine term in the result has opposite nonzero imaginary limits proportional to sinh(π/2). The affine residual vanishes at the witness and cannot cancel the jump. -/
theorem rule49_sinXLogTimesLogNondegenerate_counterexample_complex : ¬ rule49_sinXLogTimesLogNondegenerate.Holds .complex := by
  have he : (Real.exp Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos Real.pi).ne'
  apply badRec rule49_sinXLogTimesLogNondegenerate rfl lp37TrigSinXLog_env
  · simp [rule49_sinXLogTimesLogNondegenerate]
  · norm_num [rule49_sinXLogTimesLogNondegenerate, Cond.Holds, Defined, eval, Interp.complex, lp37TrigSinXLog_env]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
    norm_num [rule49_sinXLogTimesLogNondegenerate, Defined, eval, Interp.complex, lp37TrigSinXLog_env, he, hz]
  · intro k hc
    let P (p : ℂ × ℂ) := -Complex.cos ((1/2:ℂ) * p.1 * ((Real.pi:ℂ)+p.2)) * 2 + -((p.1+1)*k "I1")
    have hloc : (fun z => P (z,Complex.log z)) =ᶠ[𝓝 (-1:ℂ)]
        (fun z => eval Interp.complex (recEnv lp37TrigSinXLog_env (rule49_sinXLogTimesLogNondegenerate.integrals.map Prod.fst)
          (fun h z => (z + 1) * k h) rule49_sinXLogTimesLogNondegenerate.x z) rule49_sinXLogTimesLogNondegenerate.result) := by
      filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with z hz
      have logarithm : Complex.log (Complex.exp (Real.pi : ℂ) * z) = (Real.pi : ℂ) + Complex.log z := by
        simpa only [Real.log_exp,Complex.ofReal_exp] using Complex.log_ofReal_mul (Real.exp_pos Real.pi) hz
      norm_num [rule49_sinXLogTimesLogNondegenerate, eval, recEnv, Interp.complex, lp37TrigSinXLog_env, P,logarithm]
    have eq := _root_.OSR.Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) (hc.congr_of_eventuallyEq hloc)
    have up : (1/2:ℂ)*(-1)*((Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I) =
        -((Real.pi:ℂ)/2+((Real.pi:ℂ)/2)*Complex.I) := by ring
    have dn : (1/2:ℂ)*(-1)*((Real.pi:ℂ)+ -((Real.pi:ℂ)*Complex.I)) =
        -((Real.pi:ℂ)/2-((Real.pi:ℂ)/2)*Complex.I) := by ring
    dsimp only [P] at eq
    rw [up,dn] at eq
    norm_num [Complex.cos_add,Complex.cos_sub,Complex.sin_mul_I,Complex.cos_pi_div_two,
      Complex.sin_pi_div_two] at eq
    have hs : Complex.sinh ((Real.pi:ℂ)/2) ≠ 0 := by
      have hs' : Real.sinh (Real.pi/2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
      exact_mod_cast hs'
    apply mul_ne_zero hs Complex.I_ne_zero
    linear_combination (1/4:ℂ)*eq

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.8 #47** with `a n ≠ 0` and `m = n - 1`, over ℝ: `d/dx (a xⁿ log (b x)) = xⁿ⁻¹ (a n log (b x) + a)`. -/
theorem rule51_nondegenerate_real : rule51_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule51_nondegenerate.conditions rule51_nondegenerate.body
    rule51_nondegenerate.result rule51_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW : env "a" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rule51_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hn0 : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule51_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule51_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule51_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule51_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have hkj : k = j - 1 := by
    have : (k : ℝ) = (j : ℝ) - 1 := by rw [← h_m, ← h_n, hmn]; ring
    exact_mod_cast this
  subst hkj
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule51_nondegenerate.body →
      0 < env "b" * w ∧ (j < 0 → ¬w = 0) := by
    intro w h
    simp [rule51_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
    first | exact ⟨h.2, h.1.2.1⟩ | exact ⟨h.1.2.2, h.1.2.1⟩ | tauto | (trace_state; sorry)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule51_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule51_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at hw'
    simp [Defined, eval, Interp.real, hkm, hkn]
    first | exact hw'.1 | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [rule51_nondegenerate, Defined, eval, Interp.real, recEnv, hkn, hm1]
    first | exact ⟨⟨⟨h2, h1⟩, hW'⟩, hn0⟩ | exact ⟨⟨h2, h1⟩, hW', hn0⟩ | tauto | (trace_state; sorry)
  · simp only [rule51_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hb0, -⟩ := hD t hF.self_of_nhds
    have ht0 : t ≠ 0 := by rintro rfl; simp at hb0
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (j - 1) * Real.sin (env "a" * t ^ j * Real.log (env "b" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, hkn]
    have hEF : eval Interp.real (Function.update env "x" t) rule51_nondegenerate.body = t ^ (j - 1) * Real.sin (env "a" * t ^ j * Real.log (env "b" * t)) * Real.log (env "b" * t) := by
      simp [rule51_nondegenerate, eval, Interp.real, hkm, hkn]
    set v1 := (env "a" * env "n")⁻¹ with hv1_def
    set ni := (env "n")⁻¹ with hni_def
    have hv : env "a" * env "n" * v1 = 1 := by rw [hv1_def]; exact mul_inv_cancel₀ hW
    have hni : env "n" * ni = 1 := by rw [hni_def]; exact mul_inv_cancel₀ hn0
    have hfun : (fun w => eval Interp.real (recEnv env (rule51_nondegenerate.integrals.map (·.1)) Φ "x" w) rule51_nondegenerate.result) =
        fun w => -1 * Real.cos (env "a" * w ^ j * Real.log (env "b" * w)) * v1 + -1 * 1 * ni * Φ "I1" w := by
      funext w
      simp [rule51_nondegenerate, eval, Interp.real, recEnv, hkn, hm1, hv1_def, hni_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "b" * w)) (env "b" * 1 / (env "b" * t)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).log hb0.ne'
    have hu : HasDerivAt (fun w => (env "a" * w ^ j * Real.log (env "b" * w))) (env "a" * ((j : ℝ) * t ^ (j - 1)) * Real.log (env "b" * t) + env "a" * t ^ j * (env "b" * 1 / (env "b" * t))) t :=
      ((hasDerivAt_zpow j t (Or.inl ht0)).const_mul (env "a")).mul hlog
    refine ((((((Real.hasDerivAt_cos _).comp t hu).const_mul (-1)).mul_const v1)).add (hΦ'.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    generalize (env "a" * t ^ j * Real.log (env "b" * t)) = Uv
    rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ (Or.inl ht0), sub_add_cancel], div_eq_mul_inv]
    have hbt : env "b" * t * (env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ hb0.ne'
    generalize t ^ (j - 1) = R
    generalize (env "b" * t)⁻¹ = Y at hbt ⊢
    generalize Real.log (env "b" * t) = Lg
    clear_value v1 ni
    simp only [h_n] at hv hni ⊢
    linear_combination (Real.sin Uv * R) * ((Lg + ni) * hv + (env "a" * v1) * hbt - (env "a" * v1) * hni)

/-- **4.7.8 #48** with `a n ≠ 0` and `m = n - 1`, over ℝ: `d/dx (a xⁿ log (b x)) = xⁿ⁻¹ (a n log (b x) + a)`. -/
theorem rule52_nondegenerate_real : rule52_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule52_nondegenerate.conditions rule52_nondegenerate.body
    rule52_nondegenerate.result rule52_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW : env "a" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rule52_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hn0 : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rule52_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule52_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule52_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule52_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have hkj : k = j - 1 := by
    have : (k : ℝ) = (j : ℝ) - 1 := by rw [← h_m, ← h_n, hmn]; ring
    exact_mod_cast this
  subst hkj
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule52_nondegenerate.body →
      0 < env "b" * w ∧ (j < 0 → ¬w = 0) := by
    intro w h
    simp [rule52_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
    first | exact ⟨h.2, h.1.2.1⟩ | exact ⟨h.1.2.2, h.1.2.1⟩ | tauto | (trace_state; sorry)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule52_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule52_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at hw'
    simp [Defined, eval, Interp.real, hkm, hkn]
    first | exact hw'.1 | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [rule52_nondegenerate, Defined, eval, Interp.real, recEnv, hkn, hm1]
    first | exact ⟨⟨⟨h2, h1⟩, hW'⟩, hn0⟩ | exact ⟨⟨h2, h1⟩, hW', hn0⟩ | tauto | (trace_state; sorry)
  · simp only [rule52_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hb0, -⟩ := hD t hF.self_of_nhds
    have ht0 : t ≠ 0 := by rintro rfl; simp at hb0
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (j - 1) * Real.cos (env "a" * t ^ j * Real.log (env "b" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, hkn]
    have hEF : eval Interp.real (Function.update env "x" t) rule52_nondegenerate.body = t ^ (j - 1) * Real.cos (env "a" * t ^ j * Real.log (env "b" * t)) * Real.log (env "b" * t) := by
      simp [rule52_nondegenerate, eval, Interp.real, hkm, hkn]
    set v1 := (env "a" * env "n")⁻¹ with hv1_def
    set ni := (env "n")⁻¹ with hni_def
    have hv : env "a" * env "n" * v1 = 1 := by rw [hv1_def]; exact mul_inv_cancel₀ hW
    have hni : env "n" * ni = 1 := by rw [hni_def]; exact mul_inv_cancel₀ hn0
    have hfun : (fun w => eval Interp.real (recEnv env (rule52_nondegenerate.integrals.map (·.1)) Φ "x" w) rule52_nondegenerate.result) =
        fun w => Real.sin (env "a" * w ^ j * Real.log (env "b" * w)) * v1 + -1 * 1 * ni * Φ "I1" w := by
      funext w
      simp [rule52_nondegenerate, eval, Interp.real, recEnv, hkn, hm1, hv1_def, hni_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "b" * w)) (env "b" * 1 / (env "b" * t)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).log hb0.ne'
    have hu : HasDerivAt (fun w => (env "a" * w ^ j * Real.log (env "b" * w))) (env "a" * ((j : ℝ) * t ^ (j - 1)) * Real.log (env "b" * t) + env "a" * t ^ j * (env "b" * 1 / (env "b" * t))) t :=
      ((hasDerivAt_zpow j t (Or.inl ht0)).const_mul (env "a")).mul hlog
    refine (((((Real.hasDerivAt_sin _).comp t hu).mul_const v1)).add (hΦ'.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    generalize (env "a" * t ^ j * Real.log (env "b" * t)) = Uv
    rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ (Or.inl ht0), sub_add_cancel], div_eq_mul_inv]
    have hbt : env "b" * t * (env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ hb0.ne'
    generalize t ^ (j - 1) = R
    generalize (env "b" * t)⁻¹ = Y at hbt ⊢
    generalize Real.log (env "b" * t) = Lg
    clear_value v1 ni
    simp only [h_n] at hv hni ⊢
    linear_combination (Real.cos Uv * R) * ((Lg + ni) * hv + (env "a" * v1) * hbt - (env "a" * v1) * hni)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule49_sinXLogTimesLogNondegenerate_real : rule49_sinXLogTimesLogNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule49_sinXLogTimesLogNondegenerate.conditions rule49_sinXLogTimesLogNondegenerate.body rule49_sinXLogTimesLogNondegenerate.result rule49_sinXLogTimesLogNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "a") (.int 0)) (by simp [rule49_sinXLogTimesLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hN0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule49_sinXLogTimesLogNondegenerate.body → 0 < env "b" * w := by
    intro w h
    simp [rule49_sinXLogTimesLogNondegenerate, Defined, eval, Interp.real] at h
    first | exact h.1 | exact h.2 | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule49_sinXLogTimesLogNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, Interp.real]
    first | exact hD w hw | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule49_sinXLogTimesLogNondegenerate, Defined, eval, Interp.real, recEnv, hm1, hN0]
    first | exact hD w hw | (trace_state; sorry)
  · simp only [rule49_sinXLogTimesLogNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hbt := hD t hF.self_of_nhds
    have ht0 : t ≠ 0 := by rintro rfl; simp at hbt
    have hfun : (fun w => eval Interp.real (recEnv env (rule49_sinXLogTimesLogNondegenerate.integrals.map (·.1)) Φ "x" w) rule49_sinXLogTimesLogNondegenerate.result) =
        fun w => -1 * Real.cos (env "a" * w * Real.log (env "b" * w)) * (env "a")⁻¹ + -Φ "I1" w := by
      funext w
      simp [rule49_sinXLogTimesLogNondegenerate, eval, Interp.real, recEnv, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hlog : HasDerivAt (fun w => Real.log (env "b" * w)) (env "b" * 1 / (env "b" * t)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).log hbt.ne'
    have hu : HasDerivAt (fun w => env "a" * w * Real.log (env "b" * w))
        (env "a" * 1 * Real.log (env "b" * t) + env "a" * t * (env "b" * 1 / (env "b" * t))) t :=
      ((hasDerivAt_id' t).const_mul (env "a")).mul hlog
    have hT := (Real.hasDerivAt_cos _).comp t hu
    refine (((hT.const_mul (-1)).mul_const _).add hΦ.neg).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rule49_sinXLogTimesLogNondegenerate, eval, Interp.real]
    have hb0 : env "b" ≠ 0 := by rintro h; simp [h] at hbt
    first | (field_simp; ring) | (trace_state; sorry)

theorem rule50_cosXLogTimesLogNondegenerate_real : rule50_cosXLogTimesLogNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule50_cosXLogTimesLogNondegenerate.conditions rule50_cosXLogTimesLogNondegenerate.body rule50_cosXLogTimesLogNondegenerate.result rule50_cosXLogTimesLogNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "a") (.int 0)) (by simp [rule50_cosXLogTimesLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hN0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule50_cosXLogTimesLogNondegenerate.body → 0 < env "b" * w := by
    intro w h
    simp [rule50_cosXLogTimesLogNondegenerate, Defined, eval, Interp.real] at h
    first | exact h.1 | exact h.2 | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule50_cosXLogTimesLogNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, Interp.real]
    first | exact hD w hw | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule50_cosXLogTimesLogNondegenerate, Defined, eval, Interp.real, recEnv, hm1, hN0]
    first | exact hD w hw | (trace_state; sorry)
  · simp only [rule50_cosXLogTimesLogNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hbt := hD t hF.self_of_nhds
    have ht0 : t ≠ 0 := by rintro rfl; simp at hbt
    have hfun : (fun w => eval Interp.real (recEnv env (rule50_cosXLogTimesLogNondegenerate.integrals.map (·.1)) Φ "x" w) rule50_cosXLogTimesLogNondegenerate.result) =
        fun w => Real.sin (env "a" * w * Real.log (env "b" * w)) * (env "a")⁻¹ + -Φ "I1" w := by
      funext w
      simp [rule50_cosXLogTimesLogNondegenerate, eval, Interp.real, recEnv, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hlog : HasDerivAt (fun w => Real.log (env "b" * w)) (env "b" * 1 / (env "b" * t)) t :=
      ((hasDerivAt_id' t).const_mul (env "b")).log hbt.ne'
    have hu : HasDerivAt (fun w => env "a" * w * Real.log (env "b" * w))
        (env "a" * 1 * Real.log (env "b" * t) + env "a" * t * (env "b" * 1 / (env "b" * t))) t :=
      ((hasDerivAt_id' t).const_mul (env "a")).mul hlog
    have hT := (Real.hasDerivAt_sin _).comp t hu
    refine ((hT.mul_const _).add hΦ.neg).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rule50_cosXLogTimesLogNondegenerate, eval, Interp.real]
    have hb0 : env "b" ≠ 0 := by rintro h; simp [h] at hbt
    first | (field_simp; ring) | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.8 #47: rewriting as another integral. -/
theorem rubi478r47Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule51_nondegenerate.conditions
      rule51_nondegenerate.body rule51_nondegenerate.result
      rule51_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule51_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := lc.ln_ne _ hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((chain (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.cos _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 h1 hp1
  have hsc0 := fc.sq (a * P.pow t n * I.ln (b * t))
  generalize I.sin (a * P.pow t n * I.ln (b * t)) = sn1 at *
  generalize I.cos (a * P.pow t n * I.ln (b * t)) = cs1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rule51_nondegenerate_fractional_real : rule51_nondegenerate.HoldsF .real :=
  rubi478r47Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 4.7.8 #48: rewriting as another integral. -/
theorem rubi478r48Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule52_nondegenerate.conditions
      rule52_nondegenerate.body rule52_nondegenerate.result
      rule52_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule52_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := lc.ln_ne _ hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.sin _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 h1 hp1
  have hsc0 := fc.sq (a * P.pow t n * I.ln (b * t))
  generalize I.sin (a * P.pow t n * I.ln (b * t)) = sn1 at *
  generalize I.cos (a * P.pow t n * I.ln (b * t)) = cs1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rule52_nondegenerate_fractional_real : rule52_nondegenerate.HoldsF .real :=
  rubi478r48Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule31_fractional_real : CRule.HoldsF rule31 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule32_fractional_real : CRule.HoldsF rule32 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule35_fractional_real : CRule.HoldsF rule35 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rule36_fractional_real : CRule.HoldsF rule36 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rule41_fractional_real : CRule.HoldsF rule41 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule42_fractional_real : CRule.HoldsF rule42 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule47_fractional_real : CRule.HoldsF rule47 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rule48_fractional_real : CRule.HoldsF rule48 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

end

end OSR.Rubi.S4_7_8

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_7_8.rule50_cosXLogTimesLog_real : OSR.Rubi.S4_7_8.rule50_cosXLogTimesLog.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_8.rule50_cosXLogTimesLogNondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_8.rule50_cosXLogTimesLog, OSR.Rubi.S4_7_8.rule50_cosXLogTimesLogNondegenerate]) (by simp)
    OSR.Rubi.S4_7_8.rule50_cosXLogTimesLogNondegenerate_real

theorem OSR.Rubi.S4_7_8.rule51_fractional_real : OSR.Rubi.S4_7_8.rule51.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_8.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_8.rule51, OSR.Rubi.S4_7_8.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_7_8.rule51])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_7_8.rule51])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_8.rule51])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_8.rule51_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_8.rule51_real : OSR.Rubi.S4_7_8.rule51.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_8.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_8.rule51, OSR.Rubi.S4_7_8.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_7_8.rule51])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_7_8.rule51])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_8.rule51])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_8.rule51_nondegenerate_real

theorem OSR.Rubi.S4_7_8.rule52_fractional_real : OSR.Rubi.S4_7_8.rule52.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_7_8.rule52_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_8.rule52, OSR.Rubi.S4_7_8.rule52_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_7_8.rule52])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_7_8.rule52])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_8.rule52])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_8.rule52_nondegenerate_fractional_real

theorem OSR.Rubi.S4_7_8.rule52_real : OSR.Rubi.S4_7_8.rule52.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_8.rule52_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S4_7_8.rule52, OSR.Rubi.S4_7_8.rule52_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S4_7_8.rule52])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_7_8.rule52])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_7_8.rule52])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_7_8.rule52_nondegenerate_real

theorem OSR.Rubi.S4_7_8.rule49_sinXLogTimesLog_real : OSR.Rubi.S4_7_8.rule49_sinXLogTimesLog.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_7_8.rule49_sinXLogTimesLogNondegenerate) rfl []
    (by simp [OSR.Rubi.S4_7_8.rule49_sinXLogTimesLog, OSR.Rubi.S4_7_8.rule49_sinXLogTimesLogNondegenerate]) (by simp)
    OSR.Rubi.S4_7_8.rule49_sinXLogTimesLogNondegenerate_real
