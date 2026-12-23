module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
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
public import OSR.Rubi.C6.S6_7_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_8

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem nearNonzero {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

theorem realNonzero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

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
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem sourceCoshCut_hs : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_8_r47 with non-degeneracy conditions (numerically checked) -/
def rule51_nondegenerate : CRule where
  id := "integration.rubi_6_7_8_r47_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 11960
  description := "RUBI 6.7.8 #47"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:47" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#47"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- complex: counterexample at x=-1 with a=-1/2, b=exp(1), other parameters 0. The source conditions hold and the integrand is defined near x=-1. Discontinuity of the primitive across the negative-real logarithm cut (Lean theorem OSR.SourceCoshCut.rubi678r47Nondeg_refuted_complex). -/
theorem rule51_nondegenerate_counterexample_complex : ¬ rule51_nondegenerate.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then -(2:ℂ)⁻¹ else if s = "b" then (Real.exp 1 : ℝ) else 0
  let H := rule51_nondegenerate.integrals[0]!.2
  let slope := eval Interp.complex (Function.update env "x" (-1:ℂ)) H
  let Φ (_ : String) (w : ℂ) := w*slope
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have he : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
  intro rule
  have guards : ∀ g ∈ rule51_nondegenerate.conditions, g.Holds Interp.complex env := by
    norm_num [rule51_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env]
  have near : ∀ᶠ z in 𝓝 (-1:ℂ), z ≠ 0 := eventually_ne_nhds (by norm_num)
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env "x" z) rule51_nondegenerate.body := by
    filter_upwards [near] with z hz
    norm_num [rule51_nondegenerate, Defined, eval, Interp.complex, env,hz,he]
  have slopes : ∀ i ∈ rule51_nondegenerate.integrals, HasDerivAt (Φ i.1)
      (eval Interp.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rule51_nondegenerate, List.mem_singleton] at hi
    subst i
    simpa [Φ,slope,H,rule51_nondegenerate] using ((hasDerivAt_id' (-1:ℂ)).mul_const slope)
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.cosh (-(2:ℂ)⁻¹*p.1*(1+p.2))*(-2) - p.1*slope
  have rep : (fun w : ℂ => eval Interp.complex (recEnv env (rule51_nondegenerate.integrals.map Prod.fst) Φ "x" w) rule51_nondegenerate.result) =ᶠ[𝓝 (-1:ℂ)]
      fun w => P (w, Complex.log w) := by
    filter_upwards [near] with w hw
    have mulLog : Complex.log (Complex.exp 1 * w) = 1 + Complex.log w := by
      simpa using Complex.log_ofReal_mul (Real.exp_pos 1) hw
    simp [P,rule51_nondegenerate,eval,recEnv,Φ,Interp.complex,env,im,mulLog,sub_eq_add_neg]
  have hcP := hc.congr rep
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hcP
  dsimp [P] at eq
  simp only [neg_mul,neg_neg,mul_add,mul_one,mul_neg,Complex.cosh_add,
    Complex.sinh_neg,Complex.cosh_neg,Toolkit.complex_cosh_half_pi_mul_I,sourceCoshCut_hs,mul_zero,zero_add,mul_neg] at eq
  have nonzero : Complex.sinh (2:ℂ)⁻¹ ≠ 0 := by
    have hh := (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<2⁻¹)).ne'
    have lift : ((Real.sinh (2:ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh
    simpa [Complex.ofReal_sinh] using lift
  apply mul_ne_zero nonzero Complex.I_ne_zero
  linear_combination (-1/4:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def sourceCutSpecialisation_extend (env : String → ℂ) (s : String) : ℂ :=
  if s = "n" then 1 else if s = "m" then 0 else env s

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_8_r49 with non-degeneracy conditions (numerically checked) -/
def rule53_nondegenerate : CRule where
  id := "integration.rubi_6_7_8_r49_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0)]
  priority := 11976
  description := "RUBI 6.7.8 #49"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:49" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#49"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- At n=1 and m=0 this claimed recurrence contains the previously refuted instance. -/
theorem rule53_nondegenerate_counterexample_complex : ¬ rule53_nondegenerate.Holds .complex := by
  intro bigger
  apply rule51_nondegenerate_counterexample_complex
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rule51_nondegenerate])
  normalise [Cond.Holds, Defined, eval, Interp.complex] at ha
  have cg : ∀ g ∈ rule53_nondegenerate.conditions, g.Holds Interp.complex (sourceCutSpecialisation_extend env) := by
    normalise [rule53_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,sourceCutSpecialisation_extend,ha]
  have dom : ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update (sourceCutSpecialisation_extend env) "x" z) rule53_nondegenerate.body := by
    filter_upwards [source] with z hz
    normalise [rule53_nondegenerate,rule51_nondegenerate,Defined,eval,Interp.complex,sourceCutSpecialisation_extend] at hz ⊢
    exact hz
  have h := bigger (sourceCutSpecialisation_extend env) cg t dom
  simpa [rule53_nondegenerate,rule51_nondegenerate,Defined,eval,Interp.complex,recEnv,sourceCutSpecialisation_extend] using h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem sourceHyperbolicCut_hs : Complex.sinh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = Complex.I := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_8_r48 with non-degeneracy conditions (numerically checked) -/
def rule52_nondegenerate : CRule where
  id := "integration.rubi_6_7_8_r48_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.var "x")) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 11967
  description := "RUBI 6.7.8 #48"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:48" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#48"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- complex: counterexample at x=-1 with a=1/2, b=1, other parameters 0. The source conditions hold and the integrand is defined near x=-1. The output has unequal limits on the two lips of the principal logarithm cut. The residual slope at the witness is cosh(-i*pi/2) = 0 (Lean theorem OSR.SourceHyperbolicCut.rubi678r48Nondeg_refuted_complex). -/
theorem rule52_nondegenerate_counterexample_complex : ¬ rule52_nondegenerate.Holds .complex := by
  let env : String → ℂ := fun s => if s = "a" then (2:ℂ)⁻¹ else if s = "b" then 1 else 0
  let Φ (_ : String) (_ : ℂ) : ℂ := 0
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rule52_nondegenerate.conditions, g.Holds Interp.complex env := by
    norm_num [rule52_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update env "x" z) rule52_nondegenerate.body := by
    filter_upwards [eventually_ne_nhds (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))] with z hz
    norm_num [rule52_nondegenerate, Defined, eval, Interp.complex, env,hz]
  have slopes : ∀ i ∈ rule52_nondegenerate.integrals, HasDerivAt (Φ i.1)
      (eval Interp.complex (Function.update env "x" (-1:ℂ)) i.2) (-1) := by
    intro i hi
    simp only [rule52_nondegenerate, List.mem_singleton] at hi
    subst i
    simpa [eval, Interp.complex, env, Φ, Complex.log_neg_one, neg_mul, Toolkit.complex_cosh_half_pi_mul_I] using (hasDerivAt_const (-1:ℂ) (0:ℂ))
  have hc := (((rule env guards (-1) dom).2 Φ slopes).2).continuousAt
  let P (p : ℂ × ℂ) := Complex.sinh ((2:ℂ)⁻¹*p.1*p.2)*2
  have rep : (fun w : ℂ => eval Interp.complex (recEnv env (rule52_nondegenerate.integrals.map Prod.fst) Φ "x" w) rule52_nondegenerate.result) =
      fun w => P (w, Complex.log w) := by
    funext w
    simp [P, rule52_nondegenerate, eval, recEnv, Φ, Interp.complex, env,im]
  change ContinuousAt (fun w : ℂ => eval Interp.complex (recEnv env (rule52_nondegenerate.integrals.map Prod.fst) Φ "x" w) rule52_nondegenerate.result) (-1) at hc
  rw [rep] at hc
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp [P] at eq
  simp only [neg_mul, mul_neg, neg_neg, mul_one, Complex.sinh_neg, sourceHyperbolicCut_hs] at eq
  apply Complex.I_ne_zero
  linear_combination (-1/4:ℂ)*eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_8_r50 with non-degeneracy conditions (numerically checked) -/
def rule54_nondegenerate : CRule where
  id := "integration.rubi_6_7_8_r50_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0)]
  priority := 11985
  description := "RUBI 6.7.8 #50"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:50" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#50"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- At n=1 and m=0 this claimed recurrence contains the previously refuted instance. -/
theorem rule54_nondegenerate_counterexample_complex : ¬ rule54_nondegenerate.Holds .complex := by
  intro bigger
  apply rule52_nondegenerate_counterexample_complex
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rule52_nondegenerate])
  normalise [Cond.Holds, Defined, eval, Interp.complex] at ha
  have cg : ∀ g ∈ rule54_nondegenerate.conditions, g.Holds Interp.complex (sourceCutSpecialisation_extend env) := by
    normalise [rule54_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,sourceCutSpecialisation_extend,ha]
  have dom : ∀ᶠ z in 𝓝 t, Defined Interp.complex (Function.update (sourceCutSpecialisation_extend env) "x" z) rule54_nondegenerate.body := by
    filter_upwards [source] with z hz
    normalise [rule54_nondegenerate,rule52_nondegenerate,Defined,eval,Interp.complex,sourceCutSpecialisation_extend] at hz ⊢
    exact hz
  have h := bigger (sourceCutSpecialisation_extend env) cg t dom
  simpa [rule54_nondegenerate,rule52_nondegenerate,Defined,eval,Interp.complex,recEnv,sourceCutSpecialisation_extend] using h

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
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule51_nondegenerate_real : rule51_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule51_nondegenerate.conditions rule51_nondegenerate.body
    rule51_nondegenerate.result rule51_nondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule51_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule51_nondegenerate.body →
      0 < env "b" * w := by
    intro w h
    simp [rule51_nondegenerate, Defined, eval, Interp.real] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule51_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule51_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rule51_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule51_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule51_nondegenerate.result) =
            fun w => Real.cosh (env "a" * w * Real.log (env "b" * w)) * (env "a")⁻¹ + -Φ "I1" w :=
            by
      funext w
      simp [rule51_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hL := ((hasDerivAt_id' t).const_mul (env "b")).log h0.ne'
    have hG := ((hasDerivAt_id' t).const_mul (env "a")).mul hL
    have hX := (Real.hasDerivAt_cosh _).comp t hG
    refine ((hX.mul_const _).add hΦ1.neg).congr_deriv ?_
    simp [rule51_nondegenerate, eval, Interp.real, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hb : env "b" ≠ 0 := (mul_ne_zero_iff.mp h0.ne').1
    have ht : t ≠ 0 := (mul_ne_zero_iff.mp h0.ne').2
    field_simp
    ring

theorem rule52_nondegenerate_real : rule52_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule52_nondegenerate.conditions rule52_nondegenerate.body
    rule52_nondegenerate.result rule52_nondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule52_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule52_nondegenerate.body →
      0 < env "b" * w := by
    intro w h
    simp [rule52_nondegenerate, Defined, eval, Interp.real] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule52_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule52_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rule52_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule52_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule52_nondegenerate.result) =
            fun w => Real.sinh (env "a" * w * Real.log (env "b" * w)) * (env "a")⁻¹ + -Φ "I1" w :=
            by
      funext w
      simp [rule52_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hL := ((hasDerivAt_id' t).const_mul (env "b")).log h0.ne'
    have hG := ((hasDerivAt_id' t).const_mul (env "a")).mul hL
    have hX := (Real.hasDerivAt_sinh _).comp t hG
    refine ((hX.mul_const _).add hΦ1.neg).congr_deriv ?_
    simp [rule52_nondegenerate, eval, Interp.real, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hb : env "b" ≠ 0 := (mul_ne_zero_iff.mp h0.ne').1
    have ht : t ≠ 0 := (mul_ne_zero_iff.mp h0.ne').2
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rule53_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule53_nondegenerate_real : rule53_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule53_nondegenerate.conditions rule53_nondegenerate.body rule53_nondegenerate.result rule53_nondegenerate.integrals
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
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (rule53_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rule53_nondegenerate, Defined, eval, hkm] at h0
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
  rcases hkn : Interp.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rule53_nondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (Interp.real.toInt?_eq _ _).1 hkn
  have hon1 : Interp.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hzm : (km : ℝ) = (kn : ℝ) - 1 := by
    have h := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule53_nondegenerate])
    simp [Cond.Holds, Defined, eval, (Interp.real.toInt?_eq _ _).1 hkm, (Interp.real.toInt?_eq _
        _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  have h0 := hF.self_of_nhds
  simp [dln, rule53_nondegenerate, Defined, eval, hem, hen, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule53_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rule53_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
  · simp [Calc.real, eval, Ok, Expr.varList, hm1, hc1, hen, Interp.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, Defined, eval, hm1, hc1, hen, Interp.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto
  · simp [Calc.real, rule53_nondegenerate, eval, Ok, Expr.varList, hc0, hem, hen, hqn1, Interp.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, rule53_nondegenerate, Defined, eval, hc0, hem, hen, hqn1, Interp.toInt?_cast]
    simp_all
  · simp [rule53_nondegenerate, eval, d, hm1, hm11, hc0, hem, hen, hqn1, Interp.toInt?_cast]
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    have hz0 : t ≠ 0 ∨ 0 ≤ kn + -1 := by
      rcases lt_or_ge (kn + -1) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show t ^ (kn) = t ^ (kn + -1) * t ^ 1 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing (t) (kn + -1) 1 hz0
      rwa [show kn + -1 + ((1 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    try generalize t ^ (kn + -1) = P0
    try casesm* _ ∧ _
    field_simp
    grind

set_option maxHeartbeats 1000000 in
/-- RUBI rule54_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule54_nondegenerate_real : rule54_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule54_nondegenerate.conditions rule54_nondegenerate.body rule54_nondegenerate.result rule54_nondegenerate.integrals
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
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (rule54_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rule54_nondegenerate, Defined, eval, hkm] at h0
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
  rcases hkn : Interp.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rule54_nondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (Interp.real.toInt?_eq _ _).1 hkn
  have hon1 : Interp.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hzm : (km : ℝ) = (kn : ℝ) - 1 := by
    have h := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule54_nondegenerate])
    simp [Cond.Holds, Defined, eval, (Interp.real.toInt?_eq _ _).1 hkm, (Interp.real.toInt?_eq _
        _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  have h0 := hF.self_of_nhds
  simp [dln, rule54_nondegenerate, Defined, eval, hem, hen, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule54_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rule54_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
  · simp [Calc.real, eval, Ok, Expr.varList, hm1, hc1, hen, Interp.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, Defined, eval, hm1, hc1, hen, Interp.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto
  · simp [Calc.real, rule54_nondegenerate, eval, Ok, Expr.varList, hc0, hem, hen, hqn1, Interp.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, rule54_nondegenerate, Defined, eval, hc0, hem, hen, hqn1, Interp.toInt?_cast]
    simp_all
  · simp [rule54_nondegenerate, eval, d, hm1, hm11, hc0, hem, hen, hqn1, Interp.toInt?_cast]
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    have hz0 : t ≠ 0 ∨ 0 ≤ kn + -1 := by
      rcases lt_or_ge (kn + -1) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show t ^ (kn) = t ^ (kn + -1) * t ^ 1 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing (t) (kn + -1) 1 hz0
      rwa [show kn + -1 + ((1 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    try generalize t ^ (kn + -1) = P0
    try casesm* _ ∧ _
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.8 #49: rewriting as another integral. -/
theorem rubi678r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule53_nondegenerate.conditions
      rule53_nondegenerate.body rule53_nondegenerate.result
      rule53_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule53_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := lc.ln_ne _ hb5.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a * P.pow x n * I.ln (b * x)) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 h1 hp1
  have hsc0 := fc.hsq (a * P.pow t n * I.ln (b * t))
  generalize I.fn Op1.sinh (a * P.pow t n * I.ln (b * t)) = sh1 at *
  generalize I.fn Op1.cosh (a * P.pow t n * I.ln (b * t)) = ch1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rule53_nondegenerate_fractional_real : rule53_nondegenerate.HoldsF .real :=
  rubi678r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

/-- 6.7.8 #50: rewriting as another integral. -/
theorem rubi678r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule54_nondegenerate.conditions
      rule54_nondegenerate.body rule54_nondegenerate.result
      rule54_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule54_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := lc.ln_ne _ hb5.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a * P.pow x n * I.ln (b * x)) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 h1 hp1
  have hsc0 := fc.hsq (a * P.pow t n * I.ln (b * t))
  generalize I.fn Op1.sinh (a * P.pow t n * I.ln (b * t)) = sh1 at *
  generalize I.fn Op1.cosh (a * P.pow t n * I.ln (b * t)) = ch1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rule54_nondegenerate_fractional_real : rule54_nondegenerate.HoldsF .real :=
  rubi678r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule33_fractional_real : CRule.HoldsF rule33 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule34_fractional_real : CRule.HoldsF rule34 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule37_fractional_real : CRule.HoldsF rule37 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rule38_fractional_real : CRule.HoldsF rule38 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rule43_fractional_real : CRule.HoldsF rule43 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule44_fractional_real : CRule.HoldsF rule44 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule49_fractional_real : CRule.HoldsF rule49 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rule50_fractional_real : CRule.HoldsF rule50 .real :=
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

end OSR.Rubi.S6_7_8

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S6_7_8.rule51_real : OSR.Rubi.S6_7_8.rule51.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_8.rule51_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_8.rule51, OSR.Rubi.S6_7_8.rule51_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_8.rule51_nondegenerate_real

theorem OSR.Rubi.S6_7_8.rule52_real : OSR.Rubi.S6_7_8.rule52.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_8.rule52_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_8.rule52, OSR.Rubi.S6_7_8.rule52_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_8.rule52_nondegenerate_real

theorem OSR.Rubi.S6_7_8.rule53_fractional_real : OSR.Rubi.S6_7_8.rule53.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_8.rule53_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_8.rule53, OSR.Rubi.S6_7_8.rule53_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S6_7_8.rule53])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S6_7_8.rule53])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_8.rule53])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_8.rule53_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_8.rule53_real : OSR.Rubi.S6_7_8.rule53.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_8.rule53_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_8.rule53, OSR.Rubi.S6_7_8.rule53_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S6_7_8.rule53])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S6_7_8.rule53])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_8.rule53])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_8.rule53_nondegenerate_real

theorem OSR.Rubi.S6_7_8.rule54_fractional_real : OSR.Rubi.S6_7_8.rule54.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_7_8.rule54_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_8.rule54, OSR.Rubi.S6_7_8.rule54_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S6_7_8.rule54])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S6_7_8.rule54])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_8.rule54])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_8.rule54_nondegenerate_fractional_real

theorem OSR.Rubi.S6_7_8.rule54_real : OSR.Rubi.S6_7_8.rule54.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_8.rule54_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "n")) (.int 0))]
    (by simp [OSR.Rubi.S6_7_8.rule54, OSR.Rubi.S6_7_8.rule54_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S6_7_8.rule54])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S6_7_8.rule54])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_7_8.rule54])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_8.rule54_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule31_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have p1 := L.exp_ln_mul (2 * b * d) h1
  have h3 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h4 := L.one_add_pos _ (L.lt_mul _ _ (L.exp_pos (d * (a + b * I.ln x)))
    (L.exp_pos (d * (a + b * I.ln x))))
  have h5 := (L.root_of_pos _ h4).2
  have h6 : -1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) =
      (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) *
        I.fn .tanh (d * (a + b * I.ln x)) := by
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    rw [L.fn.tanh_eq, L.fn.sinh_exp, L.fn.cosh_exp]
    generalize I.exp (d * (a + b * I.ln x)) = X at *
    rw [show (X + X⁻¹) * 2⁻¹ = (1 + X * X) * (X⁻¹ * 2⁻¹) by field_simp; ring, mul_inv]
    have h8 : 1 + X ^ 2 ≠ 0 := by rwa [pow_two]
    field_simp
    ring
  have h7 := L.scale_mul _ _ p (.inr h4) h5 h2
  obtain ⟨h8, -, h9⟩ := L.scale _ _ p (.inr h4) h7
  have h10 := L.pow_ne h8
  rw [h3, h6, h9]
  refine ⟨⟨⟨p1.1, h7⟩, ⟨p1.1, h8⟩, h10⟩, ?_⟩
  generalize P.pow (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) p = D at *
  field_simp

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_linear LnLaws.real

theorem rule35_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have p1 := L.exp_ln_mul (2 * b * d) h1
  have h3 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h4 := L.one_add_pos _ (L.lt_mul _ _ (L.exp_pos (d * (a + b * I.ln x)))
    (L.exp_pos (d * (a + b * I.ln x))))
  have h5 := (L.root_of_pos _ h4).2
  have h6 : -1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) =
      (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) *
        I.fn .tanh (d * (a + b * I.ln x)) := by
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    rw [L.fn.tanh_eq, L.fn.sinh_exp, L.fn.cosh_exp]
    generalize I.exp (d * (a + b * I.ln x)) = X at *
    rw [show (X + X⁻¹) * 2⁻¹ = (1 + X * X) * (X⁻¹ * 2⁻¹) by field_simp; ring, mul_inv]
    have h8 : 1 + X ^ 2 ≠ 0 := by rwa [pow_two]
    field_simp
    ring
  have h7 := L.scale_mul _ _ p (.inr h4) h5 h2
  obtain ⟨h8, -, h9⟩ := L.scale _ _ p (.inr h4) h7
  have h10 := L.pow_ne h8
  rw [h3, h6, h9]
  refine ⟨⟨⟨h0, p1.1, h7⟩, ⟨p1.1, h8⟩, h10⟩, ?_⟩
  generalize P.pow (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) p = D at *
  field_simp

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_linear LnLaws.real

theorem rule39_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.sech_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := L.exp_ln_mul (-1 * b * d * k) h1
  have p2 := L.exp_ln_mul (-2 * b * d) h1
  have h3 : 1 + I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p2.2, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.cosh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨p1.1, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .cosh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination e1

theorem rule39_fractional_real : rule39.HoldsF .real := rule39_linear LnLaws.real

theorem rule40_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.csch_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := L.exp_ln_mul (-1 * b * d * k) h1
  have p2 := L.exp_ln_mul (-2 * b * d) h1
  have h3 : 1 + -1 * I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p2.2, mul_assoc, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.sinh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
    ring
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨p1.1, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .sinh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination e1

theorem rule40_fractional_real : rule40.HoldsF .real := rule40_linear LnLaws.real

theorem rule45_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule45, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.sech_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := L.exp_ln_mul (-1 * b * d * k) h1
  have p2 := L.exp_ln_mul (-2 * b * d) h1
  have h3 : 1 + I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [p2.2, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.cosh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨⟨h0, p1.1⟩, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .cosh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination P.pow (e * x) m * e1

theorem rule45_fractional_real : rule45.HoldsF .real := rule45_linear LnLaws.real

theorem rule46_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have hw := L.pow.ne_zero _ _ h2
  rw [L.fn.csch_eq] at hw h2 ⊢
  have hv := inv_ne_zero hw
  rw [inv_inv] at hv
  have p1 := L.exp_ln_mul (-1 * b * d * k) h1
  have p2 := L.exp_ln_mul (-2 * b * d) h1
  have h3 : 1 + -1 * I.exp (-2 * a * d) * P.pow x (-2 * b * d) =
      2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [p2.2, mul_assoc, ← L.fn.exp_add, show -2 * a * d + -2 * b * d * I.ln x =
      -(d * (a + b * I.ln x)) + -(d * (a + b * I.ln x)) by ring, L.fn.exp_add, L.fn.exp_neg,
      L.fn.sinh_exp]
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    field_simp
    ring
  have h4 : I.exp (-1 * a * d * k) * P.pow x (-1 * b * d * k) =
      I.exp (-(d * (a + b * I.ln x))) ^ k := by
    rw [p1.2, ← L.fn.exp_add, ← L.exp_int_mul]; exact congrArg I.exp (by ring)
  have h5 := L.fn.exp_ne (-(d * (a + b * I.ln x)))
  have h6 := mul_ne_zero (mul_ne_zero (two_ne_zero (α := 𝕜)) h5) hv
  have q1 := L.int_pow (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  have q2 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have q3 := L.int_pow (e := (k : 𝕜)) k hw rfl rfl
  rw [h3, q1.2, q2.2, q3.2]
  refine ⟨⟨⟨h0, p1.1⟩, ⟨p2.1, q2.1⟩, zpow_ne_zero k h6⟩, q1.1, ?_⟩
  have e1 : (2 : 𝕜) ^ k * I.exp (-(d * (a + b * I.ln x))) ^ k *
      ((2 * I.exp (-(d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x))) ^ k)⁻¹ =
        (I.fn .sinh (d * (a + b * I.ln x)))⁻¹ ^ k := by
    rw [← mul_zpow, ← inv_zpow, ← mul_zpow]
    congr 1
    field_simp
  rw [← h4] at e1
  linear_combination P.pow (e * x) m * e1

theorem rule46_fractional_real : rule46.HoldsF .real := rule46_linear LnLaws.real

/-- RUBI 6.7.8 #28, with p ∈ ℤ. -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_6_7_8_r28_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.var "p")]
  priority := 206870
  description := "RUBI 6.7.8 #28"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#28"

theorem rule32_nondegenerate_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, k, rfl⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have p1 := L.exp_ln_mul (2 * b * d) h1
  have h5 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h6 := L.fn.exp_ne (d * (a + b * I.ln x))
  have e1 : -1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : 1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.sinh_exp]; field_simp; ring
  have h0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero h6)
  have h7 := mul_ne_zero h0 hch
  have h8 := mul_ne_zero h0 hs
  rw [e1, e2, L.fn.coth_eq]
  have p2 := L.int_pow (e := (k : 𝕜)) k h7 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h8 rfl rfl
  have p4 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  rw [p2.2, p3.2, p4.2]
  refine ⟨⟨⟨p1.1, p2.1⟩, ⟨p1.1, p3.1⟩, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k h0
  have h10 := zpow_ne_zero k hs
  field_simp


theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real := rule32_nondegenerate_linear LnLaws.real

/-- RUBI 6.7.8 #32, with p ∈ ℤ. -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_6_7_8_r32_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.var "p")]
  priority := 206874
  description := "RUBI 6.7.8 #32"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#32"

theorem rule36_nondegenerate_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions rule36_nondegenerate.body rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule36_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, -, -, k, rfl⟩ := hc
  obtain ⟨he, ⟨h1, h2⟩, h3⟩ := hF
  have p1 := L.exp_ln_mul (2 * b * d) h1
  have h5 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h6 := L.fn.exp_ne (d * (a + b * I.ln x))
  have e1 : -1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : 1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.sinh_exp]; field_simp; ring
  have h0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero h6)
  have h7 := mul_ne_zero h0 hch
  have h8 := mul_ne_zero h0 hs
  rw [e1, e2, L.fn.coth_eq]
  have p2 := L.int_pow (e := (k : 𝕜)) k h7 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h8 rfl rfl
  have p4 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  rw [p2.2, p3.2, p4.2]
  refine ⟨⟨⟨he, p1.1, p2.1⟩, ⟨p1.1, p3.1⟩, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k h0
  have h10 := zpow_ne_zero k hs
  field_simp


theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real := rule36_nondegenerate_linear LnLaws.real

end

end OSR.Rubi.S6_7_8
