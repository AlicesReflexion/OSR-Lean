module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3.Lemmas
public import OSR.Rubi.C3.S3_5.Lemmas
public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_5

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Lp37LogBoundary Filter Topology

noncomputable def sample (s : String) : ℂ :=
  if s="d" then -Complex.exp (-1) else if s="a" ∨ s="m" then 0 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m (a + b log(c log(d x^n)^p)), when e (m + 1) ≠ 0 and p ≠ 0 -/
def rule5_powerLogLogNondegenerate : CRule where
  id := "integration.power_log_log_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9303
  description := "∫ (e x)^m (a + b log(c log(d x^n)^p)), when e (m + 1) ≠ 0 and p ≠ 0"
  provenance := S3.Helpers.integrationRec112_migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:3" "3 Logarithms/3.5 Miscellaneous logarithms.m#3"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Lp37LogBoundary Filter Topology

/-- At x = −1 the inner logarithm is −1. A local exponential coordinate
makes the jump of the outer principal logarithm explicit. -/
theorem rule5_powerLogLogNondegenerate_counterexample_complex : ¬ rule5_powerLogLogNondegenerate.Holds .complex := by
  apply badRec rule5_powerLogLogNondegenerate rfl sample
  · intro j hj
    simp only [rule5_powerLogLogNondegenerate,List.mem_singleton] at hj
    subst j
    rfl
  · norm_num [rule5_powerLogLogNondegenerate,Cond.Holds,Defined,eval,Interp.complex,sample]
  · have ne1 : Complex.exp (-1) ≠ 1 := by
      have hh := Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)
      intro he
      apply hh.ne
      change ((Real.exp (-1):ℝ):ℂ).re = 1
      rw [Complex.ofReal_exp]
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, Complex.one_re] using congrArg Complex.re he
    have hc : Continuous (fun w : ℂ => -Complex.exp (-1)*w) := by fun_prop
    have hn : -Complex.exp (-1)*(-1:ℂ) ≠ 1 := by simpa using ne1
    filter_upwards [hc.continuousAt.eventually_ne hn,eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w h1 h0
    have nz := mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero (-1))) h0
    have nl : Complex.log (-Complex.exp (-1)*w) ≠ 0 := by
      intro hz
      have h := Complex.exp_log nz
      rw [hz,Complex.exp_zero] at h
      exact h1 h.symm
    simpa [rule5_powerLogLogNondegenerate,sample,Defined,eval,Interp.complex,h0, Complex.exp_ne_zero] using nl
  · intro k hc
    norm_num [rule5_powerLogLogNondegenerate,sample,eval,recEnv,Interp.complex] at hc
    let eqv (w : ℂ) := -Complex.exp (w+1)
    have hpt : eqv (-1) = -1 := by simp [eqv]
    have hcont : ContinuousAt eqv (-1) := by dsimp [eqv]; fun_prop
    have composed := hc.comp_of_eq hcont hpt
    let P (p : ℂ × ℂ) := eqv p.1 * p.2 + -((eqv p.1+1)*k "I1")
    have imlo : ∀ᶠ w in 𝓝 (-1:ℂ), -Real.pi < w.im :=
      Complex.continuous_im.continuousAt.tendsto.eventually_const_lt (by simp [Real.pi_pos])
    have imhi : ∀ᶠ w in 𝓝 (-1:ℂ), w.im < Real.pi :=
      Complex.continuous_im.continuousAt.tendsto.eventually_lt_const (by simp [Real.pi_pos])
    have good : ContinuousAt (fun w : ℂ => P (w,Complex.log w)) (-1) := by
      apply composed.congr_of_eventuallyEq
      filter_upwards [imlo,imhi] with w hl hh
      have eq : -Complex.exp (-1)*eqv w = Complex.exp w := by
        dsimp [eqv]
        rw [neg_mul_neg,←Complex.exp_add]
        congr 1
        ring
      have heq : -(Complex.exp (-1)*eqv w) = Complex.exp w := by simpa only [neg_mul] using eq
      simp only [Function.comp_apply, P, heq, Complex.log_exp hl hh.le]
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P,eqv]; fun_prop) good
    have nz := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    dsimp [P] at eq
    rw [hpt] at eq
    apply nz
    linear_combination (-1/2:ℂ)*eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

def s4 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="n" ∨ s="q" then 1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_3_5_r16 with NeQ[Multiply[b, n, q, Add[p, 1]], 0]; NeQ[Multiply[b, n, q], 0] (numerically checked) -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_3_5_r16_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)]
  priority := 9045
  description := "rubi_3_5_r16 with NeQ[Multiply[b, n, q, Add[p, 1]], 0]; NeQ[Multiply[b, n, q], 0] (numerically checked)"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:16" "3 Logarithms/3.5 Miscellaneous logarithms.m#16"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rule23_nondegenerate_counterexample_complex : ¬ rule23_nondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rule23_nondegenerate.conditions, g.Holds Interp.complex s4 := by
    norm_num [rule23_nondegenerate, s4, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s4 "x" w) rule23_nondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rule23_nondegenerate, s4, Defined, eval, Interp.complex, hw]
  apply badRec rule23_nondegenerate rfl s4 _ cs dom
  · intro k hc
    norm_num [rule23_nondegenerate, s4,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.2
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rule23_nondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus Filter Topology
open OSR.IntegrationNum1
open IntegrationNum1

def rule5_powerLogLogNondegenerateConstantLogTerm : CRule := { rule5_powerLogLogNondegenerate with
  id := rule5_powerLogLogNondegenerate.id ++ "_constant_log_term"
  conditions := rule5_powerLogLogNondegenerate.conditions ++ [.or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))] }

theorem rule5_powerLogLogNondegenerateConstantLogTerm_complex : rule5_powerLogLogNondegenerateConstantLogTerm.Holds .complex := by
  intro env guards t source
  have hbn := guards _ (show (.or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))) ∈ rule5_powerLogLogNondegenerateConstantLogTerm.conditions by simp [rule5_powerLogLogNondegenerateConstantLogTerm])
  have hg := guards _ (show rule5_powerLogLogNondegenerate.conditions[1]! ∈ rule5_powerLogLogNondegenerateConstantLogTerm.conditions by simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate])
  have hp0 := guards (.ne (.var "p") (.int 0)) (by simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate])
  norm_num [rule5_powerLogLogNondegenerate,Cond.Holds,Defined,eval,Interp.complex] at hg hbn hp0
  have ht := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | k
  · simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate,Defined,eval,Interp.complex,hm] at ht
  rcases hn : intValue? (env "n") with _ | n
  · simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate,Defined,eval,Interp.complex,hm,hn] at ht
  rcases hp : intValue? (env "p") with _ | p
  · simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate,Defined,eval,Interp.complex,hm,hn,hp] at ht
  have incr := readNext hm
  have mk := (intValue?_eq _ _).1 hm
  have pn : p ≠ 0 := by intro hz; simpa [hz] using (hp0 ((intValue?_eq _ _).1 hp |>.trans (by simp [hz])))
  have ln_ne (v : ℂ) (good : env "c" * Complex.log (env "d" * v ^ n) ^ p ≠ 0) :
      Complex.log (env "d" * v ^ n) ≠ 0 := by
    intro hz
    exact good (by rw [hz,zero_zpow p pn,mul_zero])
  have base : env "e"*t ≠ 0 ∨ 0 ≤ k := by
    simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate,Defined,eval,Interp.complex,hm,hn,hp] at ht
    by_cases h : k < 0
    · exact Or.inl (mul_ne_zero hg.1 (by grind))
    · exact Or.inr (by omega)
  have hk : (k:ℂ)+1 ≠ 0 := by simpa [mk] using hg.2
  constructor
  · intro j hj
    simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate] at hj
    subst j
    filter_upwards [source] with v hv
    simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate,Defined,eval,Interp.complex,hm,hn,hp] at hv ⊢
    grind
  · intro Φ _
    constructor
    · filter_upwards [source] with v hv
      simp [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate,Defined,eval,Interp.complex,recEnv,hm,hn,hp,incr,hg] at hv ⊢
      grind
    · rcases hbn with hb | hz
      · have der := Toolkit.hasDerivAt_power_primitive (env "e") t (env "a") k hg.1 hk base
        simpa [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate,eval,Interp.complex,recEnv,hm,hn,hp,incr,hb,mk] using der
      · have h0 : n=0 := by exact_mod_cast ((intValue?_eq _ _).1 hn).symm.trans hz
        subst n
        have der := Toolkit.hasDerivAt_power_primitive (env "e") t (env "a" + env "b"*Complex.log (env "c" * Complex.log (env "d") ^ p)) k hg.1 hk base
        simpa [rule5_powerLogLogNondegenerateConstantLogTerm,rule5_powerLogLogNondegenerate,eval,Interp.complex,recEnv,hm,hn,hp,incr,hz,mk] using der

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
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule5_powerLogLogNondegenerate_real : rule5_powerLogLogNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5_powerLogLogNondegenerate.conditions rule5_powerLogLogNondegenerate.body rule5_powerLogLogNondegenerate.result rule5_powerLogLogNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), Interp.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : Interp.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule5_powerLogLogNondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rule5_powerLogLogNondegenerate])
  simp [Cond.Holds, Defined, eval] at hA1
  have hp0 : env "p" ≠ 0 := by have h := hc (.ne (.var "p") (.int 0)) (by simp [rule5_powerLogLogNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_powerLogLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_powerLogLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | jp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_powerLogLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (jp : ℝ) := (intValue?_eq _ _).1 hk_p
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hjp0 : jp ≠ 0 := by intro h; apply hp0; rw [h_p, h]; simp
  have hLne : ∀ w : ℝ, 0 < env "c" * Real.log (env "d" * w ^ i) ^ jp → Real.log (env "d" * w ^ i) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow jp hjp0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_powerLogLogNondegenerate.body →
      (k < 0 → env "e" * w ≠ 0) ∧ 0 < env "d" * w ^ i ∧ 0 < env "c" * Real.log (env "d" * w ^ i) ^ jp := by
    intro w h
    simp [rule5_powerLogLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hk_p, em1, hm1, hi2, -Real.log_eq_zero] at h
    exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2.1.1.2, h.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_powerLogLogNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    simp [Defined, eval, Interp.real, hk_m, hk_n, hk_p, em1, hm1, hi2, -Real.log_eq_zero, h2, hLne w h3]
    first | done | exact ⟨fun hk => ⟨left_ne_zero_of_mul (h1 hk), right_ne_zero_of_mul (h1 hk)⟩, fun hi => by intro h0; rw [h0, zero_zpow i (by omega), mul_zero] at h2; exact lt_irrefl 0 h2⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    simp [rule5_powerLogLogNondegenerate, Defined, eval, Interp.real, recEnv, hk_m, hk_n, hk_p, em1, hm1, hi2, -Real.log_eq_zero, h2, h3, hA0, hA1]
    first | done | exact ⟨fun hk => right_ne_zero_of_mul (h1 (by omega)), fun hi => by intro h0; rw [h0, zero_zpow i (by omega), mul_zero] at h2; exact lt_irrefl 0 h2, fun _ => hLne w h3⟩ | (trace_state; sorry)
  · simp only [rule5_powerLogLogNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE', hp1', hp2'⟩ := hBody t hF.self_of_nhds
    have hLn0 := hLne t hp2'
    have hE0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE' h)
      · exact Or.inr (by omega)
    have hE1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hE0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * (Real.log (env "d" * t ^ i))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hk_m, hk_n, hk_p, em1, hm1, hi2, -Real.log_eq_zero, -Real.log_inv]
    have hEF : eval Interp.real (Function.update env "x" t) rule5_powerLogLogNondegenerate.body = (env "e" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * Real.log (env "d" * t ^ i) ^ jp)) := by
      simp [rule5_powerLogLogNondegenerate, eval, Interp.real, hk_m, hk_n, hk_p, em1, hm1, hi2, -Real.log_eq_zero]
    set W1 := (env "e" * (env "m" + 1))⁻¹ with hW1_def
    have hW2e : (env "m" + 1)⁻¹ = env "e" * W1 := by
      rw [hW1_def]; try casesm* _ ∧ _; field_simp
    have hU : env "e" * (env "m" + 1) * W1 = 1 := by
      rw [hW1_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hfun : (fun w => eval Interp.real (recEnv env (rule5_powerLogLogNondegenerate.integrals.map (·.1)) Φ "x" w) rule5_powerLogLogNondegenerate.result) =
        fun w => (env "e" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * Real.log (env "d" * w ^ i) ^ jp)) * W1 +
          -1 * env "b" * env "n" * env "p" * (env "e" * W1) * Φ "I1" w := by
      funext w
      rw [← hW2e]
      simp [rule5_powerLogLogNondegenerate, eval, Interp.real, recEnv, hk_m, hk_n, hk_p, em1, hm1, hi2, -Real.log_eq_zero, hW1_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hLn := Toolkit.hasDerivAt_log_monomial (env "d") t i hp1'
    have hZ := Toolkit.mul_div_of_log_monomial (env "d") t i hp1'
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (Real.log (env "d" * t ^ i)) jp hp2').comp t hLn
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hE1) ((hasDerivAt_id' t).const_mul (env "e"))
    refine (((hEp.mul hΛ).mul_const W1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hE0, div_eq_mul_inv (jp : ℝ)]
    have hLi : (Real.log (env "d" * t ^ i)) * (Real.log (env "d" * t ^ i))⁻¹ = 1 := mul_inv_cancel₀ hLn0
    generalize (env "e" * t) ^ k = Em
    generalize (i : ℝ) / t = Z at hZ ⊢
    generalize (Real.log (env "d" * t ^ i))⁻¹ = Li at hLi ⊢
    generalize (env "a" + env "b" * Real.log (env "c" * Real.log (env "d" * t ^ i) ^ jp)) = Lam
    clear_value W1
    simp only [h_m, h_n, h_p] at hU ⊢
    push_cast
    linear_combination (Em * Lam) * hU + (Em * env "e" * env "b" * (jp : ℝ) * Li * W1) * hZ

end

section
open OSR OSR.Calculus

/-- integration.power_log_log_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule5_powerLogLogNondegenerateConstantLogTerm_real : rule5_powerLogLogNondegenerateConstantLogTerm.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5_powerLogLogNondegenerateConstantLogTerm.conditions rule5_powerLogLogNondegenerateConstantLogTerm.body rule5_powerLogLogNondegenerateConstantLogTerm.result rule5_powerLogLogNondegenerateConstantLogTerm.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" rule5_powerLogLogNondegenerate.conditions rule5_powerLogLogNondegenerate.body rule5_powerLogLogNondegenerate.result rule5_powerLogLogNondegenerate.integrals from rule5_powerLogLogNondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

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

/-- **3.5 #16** with `b n q (p + 1) ≠ 0` and `r = q - 1`, over ℝ: `d/dx (a xᵐ + b log(c xⁿ)^q)
= a m xᵐ⁻¹ + b q n log(c xⁿ)^(q-1)/x`. -/
theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
    rule23_nondegenerate.result rule23_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW1 : (env "b" * env "n" * env "q" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule23_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "n" * env "q") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)) (by simp [rule23_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrq : env "r" = env "q" + -1 * 1 := by
    have h := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule23_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_p : env "p" = (i : ℝ) := (intValue?_eq _ _).1 hkp
  have h_q : env "q" = (l : ℝ) := (intValue?_eq _ _).1 hkq
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have h_r : env "r" = (rr : ℝ) := (intValue?_eq _ _).1 hkr
  have hrr : rr = l - 1 := by
    have : (rr : ℝ) = (l : ℝ) - 1 := by rw [← h_r, ← h_q, hrq]; ring
    exact_mod_cast this
  subst hrr
  have e1 : intValue? (env "p" + 1) = some (i + 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule23_nondegenerate.body →
      w ≠ 0 ∧ 0 < env "c" * w ^ j ∧ (l < 1 → Real.log (env "c" * w ^ j) ≠ 0) ∧ (i < 0 → (env "a" * w ^ k + env "b" * Real.log (env "c" * w ^ j) ^ l) ≠ 0) := by
    intro w h
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hkq, hkn, hkr, hm1, -Real.log_eq_zero] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | tauto | (trace_state; sorry)
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    subst hi'
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [Defined, eval, Interp.real, hkm, hkq, hkn, e2, e2', -Real.log_eq_zero, h1, h2]
    exact ⟨fun h => h3 (by omega), i, hkp, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rule23_nondegenerate, Defined, eval, Interp.real, recEnv, hkm, hkq, hkn, e1, hm1, -Real.log_eq_zero, h1, h2]
    exact ⟨⟨⟨fun h => h3 (by omega), fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hc0, hL1, hS0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (k - 1) * (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, hkq, hkn, hkp, e2, e2']
    have hEF : eval Interp.real (Function.update env "x" t) rule23_nondegenerate.body = Real.log (env "c" * t ^ j) ^ (l - 1) * (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i * t⁻¹ := by
      simp [rule23_nondegenerate, eval, Interp.real, hkm, hkp, hkq, hkn, hkr, hm1]
      try ring
    set u1 := (env "b" * env "n" * env "q" * (env "p" + 1))⁻¹ with hu1_def
    set u2 := (env "b" * env "n" * env "q")⁻¹ with hu2_def
    have hU1 : (env "b" * env "n" * env "q" * (env "p" + 1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "b" * env "n" * env "q") * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval Interp.real (recEnv env (rule23_nondegenerate.integrals.map (·.1)) Φ "x" w) rule23_nondegenerate.result) =
        fun w => (env "a" * w ^ k + env "b" * Real.log (env "c" * w ^ j) ^ l) ^ (i + 1) * u1 + -1 * env "a" * env "m" * u2 * Φ "I1" w := by
      funext w
      simp [rule23_nondegenerate, eval, Interp.real, recEnv, hkm, hkq, hkn, e1, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hLz : Real.log (env "c" * t ^ j) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 1
      · exact Or.inl (hL1 h)
      · exact Or.inr (by omega)
    have hSz : (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ≠ 0 ∨ 0 ≤ i + 1 := by
      by_cases h : i < 0
      · exact Or.inl (hS0 h)
      · exact Or.inr (by omega)
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hc0
    have hLq := (hasDerivAt_zpow l _ hLz).comp t hlog
    have hxk := hasDerivAt_zpow k t (Or.inl ht0)
    have hS := (hxk.const_mul (env "a")).add (hLq.const_mul (env "b"))
    have hSp := (hasDerivAt_zpow (i + 1) _ hSz).comp t hS
    refine ((hSp.mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have htX := Toolkit.mul_div_of_log_monomial _ t j hc0
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    generalize (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i = Sp
    try rw [show t ^ k = t ^ (k - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ (Or.inl ht0), sub_add_cancel]]
    generalize t ^ (k - 1) = R
    generalize Real.log (env "c" * t ^ j) ^ (l - 1) = Lq1
    generalize (j : ℝ) / t = X at htX ⊢
    generalize t⁻¹ = ti at hti ⊢
    clear_value u1 u2
    simp only [h_m, h_p, h_q, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination Sp * ((1 * (env "a" * (k : ℝ) * R + env "b" * (l : ℝ) * Lq1 * X) * u2) * hU1 + (-(1 * (env "a" * (k : ℝ) * R + env "b" * (l : ℝ) * Lq1 * X) * ((i : ℝ) + 1) * u1) + 1 * Lq1 * ti + 0 * R) * hU2 + (-(0 * R) - 1 * u2 * env "b" * (l : ℝ) * Lq1 * X) * hti + (1 * u2 * env "b" * (l : ℝ) * Lq1 * ti) * htX)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.5 #15: rewriting as another integral. -/
theorem rubi35r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, ⟨hbe, hbf⟩, hbg⟩, hbh⟩, hbj⟩ := hF
  obtain ⟨he1, hi1, ho1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_of_closed_neg_one hbj.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hp1 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj h1 hp1
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W1 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz8 : a * W5 + b * W3 = z8 at *
  field_simp

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rubi35r15_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.5 #16: rewriting as another integral. -/
theorem rubi35r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body rule23_nondegenerate.result
      rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, ⟨hbe, hbf⟩, hbg⟩, hbh⟩, hbj⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, ⟨hn6, hn7⟩, hn8⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_of_closed_neg_one hbj.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbh.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd2.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbd.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbg.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbh0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hbd0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz8 : a * W6 + b * W4 = z8 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz8
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  rubi35r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction (derivative% rule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := I.ln (d * P.pow x n)) (e := p + -1) (r := P.pow (I.ln (d
      * P.pow x n)) p * (I.ln (d * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨⟨H5, H6⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨H5, H6⟩, H7⟩, H8⟩, fun _ => FnDeriv.ln lc H6 rfl,
      fun _ => FnDeriv.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (I.ln (d * P.pow x n)) p ≠ 0 := (L.pow_ne H7)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx3 : I.ln (d * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize I.ln (d * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  field_simp
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real .real

end

end OSR.Rubi.S3_5

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S3_5.rule5_powerLogLog_real : OSR.Rubi.S3_5.rule5_powerLogLog.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_5.rule5_powerLogLogNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .add (.var "m") (.int 1)) (.int 0))]
    (by simp [OSR.Rubi.S3_5.rule5_powerLogLog, OSR.Rubi.S3_5.rule5_powerLogLogNondegenerate, OSR.Toolkit.Statements.Helpers.integrationRec_v]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S3_5.rule5_powerLogLog, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S3_5.rule5_powerLogLog, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_5.rule5_powerLogLog, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_5.rule5_powerLogLogNondegenerate_real

theorem OSR.Rubi.S3_5.rule23_fractional_real : OSR.Rubi.S3_5.rule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S3_5.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0))]
    (by simp [OSR.Rubi.S3_5.rule23, OSR.Rubi.S3_5.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S3_5.rule23])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S3_5.rule23])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S3_5.rule23])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S3_5.rule23])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S3_5.rule23])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S3_5.rule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_5.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S3_5.rule23_real : OSR.Rubi.S3_5.rule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_5.rule23_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0))]
    (by simp [OSR.Rubi.S3_5.rule23, OSR.Rubi.S3_5.rule23_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S3_5.rule23])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S3_5.rule23])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S3_5.rule23])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S3_5.rule23])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S3_5.rule23])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S3_5.rule23])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_5.rule23_nondegenerate_real
