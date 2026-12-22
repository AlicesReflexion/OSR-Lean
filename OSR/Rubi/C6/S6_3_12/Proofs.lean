module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C6.S6_3_12.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_3_12

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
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
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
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

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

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
    simp [Defined, eval, Interp.real, Toolkit.intValue_real_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule3_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Real.cosh_pos,
        hc0] at h ⊢
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule3_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule3_nondegenerate.result) = fun w => env "e" *
            Real.log (Real.cosh (env "a" + env "b" * w + env "c" * w ^ 2)) * (2 * env "c")⁻¹ +
            (2 * env "c" * env "d" - env "b" * env "e") * (2 * env "c")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule3_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := ((Real.hasDerivAt_cosh _).comp t (Toolkit.hasDerivAt_quadratic_of (env "a") (env "b") (env "c")
      t)).log (Real.cosh_pos _).ne'
    have hch := (Real.cosh_pos (env "a" + env "b" * t + env "c" * t ^ 2)).ne'
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule3_nondegenerate, eval, Interp.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    simp only [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring

end

end OSR.Rubi.S6_3_12

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S6_3_12.rule3_real : OSR.Rubi.S6_3_12.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_3_12.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S6_3_12.rule3, OSR.Rubi.S6_3_12.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S6_3_12.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_3_12.rule3_nondegenerate_real
