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
public import OSR.Rubi.C3.S3.Lemmas
public import OSR.Rubi.C3.S3_1_1.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_1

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
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

/-- The integrand of `rule1` is defined exactly where `c x^k > 0`, `k`
the integer value of `n`, and `x ≠ 0` if `k < 0`. -/
theorem logMonomial_defined (env : String → ℝ) {k : ℤ}
    (hk : intValue? (env "n") = some k) (w : ℝ) :
    Defined Interp.real (Function.update env "x" w) rule1.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
  simp [rule1, Defined, eval, Interp.real, Toolkit.cx, Toolkit.nx, hk]

theorem rule1_real : rule1.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" [] rule1.body rule1.result
  rw [antiderivHoldsUnder_nil]
  intro env t hF
  obtain ⟨k, hk⟩ : ∃ k, intValue? (env "n") = some k := by
    have h := hF.self_of_nhds
    simp only [rule1, Defined, eval, Interp.real] at h
    obtain ⟨⟨-, -, -, k, hk, -⟩, -⟩ := h
    simp only [Function.update_apply, Toolkit.nx, ite_false] at hk
    exact ⟨k, hk⟩
  have hn : env "n" = k := (intValue?_eq _ _).1 hk
  have hD := logMonomial_defined env hk
  have hDG : ∀ w, Defined Interp.real (Function.update env "x" w) rule1.result ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    rw [← hD w]
    simp [rule1, Defined]
  have hE : ∀ w, eval Interp.real (Function.update env "x" w) rule1.result =
      w * Real.log (env "c" * w ^ k) + -1 * env "n" * w := by
    intro w
    simp [rule1, eval, Interp.real, Toolkit.cx, Toolkit.nx, hk]
  have hEF : eval Interp.real (Function.update env "x" t) rule1.body =
      Real.log (env "c" * t ^ k) := by
    simp [rule1, eval, Interp.real, Toolkit.cx, Toolkit.nx, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 ((hD w).1 hw)
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule1.result) =
        fun w => w * Real.log (env "c" * w ^ k) + -1 * env "n" * w := funext hE
    rw [hEF, hfun]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have h := ((hasDerivAt_id' t).mul hlog).add ((hasDerivAt_id' t).const_mul (-1 * env "n"))
    refine h.congr_deriv ?_
    rw [hn]
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

/-- **Counterexample** to `∫ log(c xⁿ) = x log(c xⁿ) - n x` over ℂ, at
`c = n = 1` and `x = -1`. -/
theorem rule1_counterexample_complex : ¬ rule1.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" [] rule1.body rule1.result
  rw [antiderivHoldsUnder_nil]
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined Interp.complex
      (Function.update (fun s => if s = "c" ∨ s = "n" then 1 else 0) "x" v) rule1.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule1, Defined, eval, Interp.complex, Toolkit.intValue_one, hv]
  have hc := (h _ (-1) hF).2.continuousAt
  apply Toolkit.not_continuous_clog (fun w l => w * l - w) (by fun_prop) (by
    intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
  convert hc using 1
  funext w
  simp [rule1, eval, Interp.complex, Toolkit.intValue_one]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_3_1_1_r3 with NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_3_1_1_r3_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9057
  description := "rubi_3_1_1_r3 with NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#3"

end

section
open OSR OSR.Calculus Filter Topology

/-- Integration by parts reduces `(a + b log(c x^n))^p` over ℝ, for every
integer `p > 0` (the fragment interprets `arith1#power` for integer exponents
only). -/
theorem rule2_real : rule2.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2.conditions rule2.body rule2.result
    rule2.integrals
  intro env hc t hF
  have hp0 : 0 < env "p" := by
    have h := hc (.gt (Toolkit.Statements.Helpers.integrationRec_v "p") (.int 0)) (by simp [rule2])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hk : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2, Defined, eval, Interp.real, hk] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2, Defined, eval, Interp.real, hkn] at h
  have hpk : env "p" = p := (intValue?_eq _ _).1 hk
  have hnk : env "n" = n := (intValue?_eq _ _).1 hkn
  have hp1 : 1 ≤ p := by
    have : (0 : ℝ) < p := hpk ▸ hp0
    exact_mod_cast this
  have hkm : intValue? (env "p" + -1) = some (p - 1) := by
    rw [intValue?_eq, hpk]; push_cast; ring
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2.body ↔
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w
    have : ¬ p < 0 := by omega
    simp [rule2, Defined, eval, Interp.real, hk, hkn, this]
  have hpos := ((hD t).1 hF.self_of_nhds).2
  have hn0 := ((hD t).1 hF.self_of_nhds).1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w).1 hw
    have : ¬ p - 1 < 0 := by omega
    simp [Defined, eval, Interp.real, hkn, hkm, this]
    exact h
  · filter_upwards [hF] with w hw
    have h := (hD w).1 hw
    have : ¬ p < 0 := by omega
    simp [rule2, Defined, eval, Interp.real, recEnv, hk, hkn, this]
    exact h
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hne : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (hn0 h)
      · exact Or.inr (by omega)
    have hA := ((((hasDerivAt_zpow n t hne).const_mul (env "c")).log hpos.ne').const_mul
      (env "b")).const_add (env "a")
    have hAp := (hasDerivAt_zpow p _ (Or.inr (by omega))).comp t hA
    have h := ((hasDerivAt_id' t).mul hAp).add (hΦ.const_mul (-1 * env "b" * env "n" * env "p"))
    have hfun : (fun w => eval Interp.real (recEnv env (rule2.integrals.map (·.1)) Φ "x" w)
        rule2.result) = fun w =>
          w * ((fun y => y ^ p) ∘ fun w => env "a" + env "b" * Real.log (env "c" * w ^ n)) w +
            -1 * env "b" * env "n" * env "p" * Φ "I1" w := by
      funext w
      simp [rule2, eval, Interp.real, recEnv, hk, hkn]
    have hval : eval Interp.real (Function.update env "x" t) rule2.body =
        (env "a" + env "b" * Real.log (env "c" * t ^ n)) ^ p := by
      simp [rule2, eval, Interp.real, hk, hkn]
    rw [hfun, hval]
    refine h.congr_deriv ?_
    simp only [Function.comp, eval, Interp.real, Function.update_self, Function.update_apply]
    simp [hkn, hkm]
    rw [hnk, hpk]
    rcases eq_or_ne n 0 with rfl | hn1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow n hn1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ n ≠ 0 := zpow_ne_zero n ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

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

/-- complex: counterexample at the branch cut of the principal logarithm: at a = 0, b = c = n = p = 1 the integrand log x is defined near x = -1, but the result x log x - Φ(x) jumps across the cut for every continuous Φ (Lean theorem logLinPow_counterexample_complex). -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule2.conditions rule2.body rule2.result
    rule2.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rule2.integrals.lookup h).map
        (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_antiderivRecHolds_discont (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rule2, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule2, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval Interp.complex (recEnv (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" then 1 else 0 : String → ℂ)
        (rule2.integrals.map (·.1)) Φ "x" v) rule2.result) = fun w => (fun w l => w * l) w (Complex.log w) + (fun w => -Φ "I1" w) w := by
      funext w
      simp [rule2, eval, recEnv, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuous_clog_add (fun w l => w * l) (by fun_prop) (by intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
      (fun w => -Φ "I1" w) (by simp only [hΦd]; fun_prop)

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

/-- **3.1.1 #3** with `b n (p + 1) ≠ 0`, over ℝ: `x (n/x) = n` makes the reduction of
`(a + b log (c xⁿ))^p` exact. -/
theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
    rule3_nondegenerate.result rule3_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hW : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkp, hkn] at h
  have hp : env "p" = (q : ℝ) := (intValue?_eq _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have hkp1 : intValue? (env "p" + 1) = some (q + 1) := (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j ∧
        (q < 0 → env "a" + env "b" * Real.log (env "c" * w ^ j) ≠ 0) := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkp, hkn] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [Defined, eval, Interp.real, hkn, hkp1]
    first | exact ⟨⟨h1, h2⟩, fun h => h3 (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [rule3_nondegenerate, Defined, eval, Interp.real, recEnv, hkn, hkp1, hm1]
    first | exact ⟨⟨⟨h1, h2⟩, fun h => h3 (by omega)⟩, hW'⟩ | exact ⟨⟨⟨h1, h2⟩, fun h => h3 (by omega)⟩, fun _ => hW'⟩ | (trace_state; sorry)
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0, hL⟩ := ht
    have hL0 : env "a" + env "b" * Real.log (env "c" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (hL (by omega))
      · exact Or.inr (by omega)
    have hLq : env "a" + env "b" * Real.log (env "c" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hL h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkn, hkp1]
    have hEF : eval Interp.real (Function.update env "x" t) rule3_nondegenerate.body =
        (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q := by
      simp [rule3_nondegenerate, eval, Interp.real, hkp, hkn]
    set u := (env "b" * env "n" * (env "p" + 1))⁻¹ with hu_def
    have hU : env "b" * env "n" * (env "p" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval Interp.real (recEnv env (rule3_nondegenerate.integrals.map (·.1)) Φ "x" w) rule3_nondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ (q + 1) * u + -1 * u * Φ "I1" w := by
      funext w
      simp [rule3_nondegenerate, eval, Interp.real, recEnv, hkn, hkp1, hu_def, hm1]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ j)) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hP := (hasDerivAt_zpow (q + 1) _ hL0).comp t hd1
    refine ((((hasDerivAt_id' t).mul hP).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have htX := Toolkit.mul_div_of_log_monomial _ t j hc0
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q = Y
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [hp, hn] at hU ⊢
    push_cast
    linear_combination Y * hU + (u * ((q : ℝ) + 1) * Y * env "b") * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.1 #3: raising `p` by 1. -/
theorem rubi311r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body rule3_nondegenerate.result
      rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hi1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi311r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule6_fractional_real : CRule.HoldsF rule6 .real :=
  Weight.log PowerCalc.real LogCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ :=
  "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_,
  _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 2) rfl))) (by decide) (by decide), fun y => ⟨⟨trivial, (inv_term
  PowerCalc.real (A := Function.update env "x" y) (e := .var "n") trivial (by simpa [evalF] using
  (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))))).1⟩, by simp [evalF,
  PowerCalc.real.pow_neg_one, mul_comm]⟩⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow (.app2
  _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)) (.var (hv _ (by decide))) (by
  decide))

end

/-! A factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_fractional_real : CRule.HoldsF rule5 .real :=
  antiderivSubstHoldsF_const (by decide) fun env H₀ => by
    have hn : env "n" ≠ 0 := value_ne_zero (e := .var "n") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hz : ∃ z : ℤ, (env "n")⁻¹ = z := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 0) rfl))
    refine ⟨(env "n" * env "c" ^ (env "n")⁻¹)⁻¹, fun v => Real.log (env "c" * v ^ env "n"), fun v hF
      => ?_⟩
    dsimp only [rule5] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have eL : ∀ u, Interp.real.ln u = Real.log u := fun _ => rfl
    have k₀ := hF.1
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hF
    change 0 < _ at k₂
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at k₁ k₂
    rw [eL] at k₃
    simp only [eL]
    have hv : v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    have e₁ : (v ^ env "n") ^ (env "n")⁻¹ = v := by
      rcases k₁ with h | ⟨-, k, hk⟩
      · rw [← Real.rpow_mul h.le, mul_inv_cancel₀ hn, Real.rpow_one]
      · obtain ⟨z, hz⟩ := hz
        have : k * z = 1 := by
          have := mul_inv_cancel₀ hn
          rw [hz, hk] at this
          exact_mod_cast this
        rw [hz, hk, Real.rpow_intCast, Real.rpow_intCast, ← zpow_mul, this, zpow_one]
    have e₂ : Real.exp (Real.log (env "c" * v ^ env "n") * (env "n")⁻¹) = env "c" ^ (env "n")⁻¹ * v
      := by
      rw [← Real.rpow_def_of_pos k₂, RealRule.mul_int hz, e₁]
    have k₄ := RealRule.rpow_ne (.inl hz) hc
    have hD : HasStrictDerivAt (fun w => Real.log (env "c" * w ^ env "n")) (env "n" * v⁻¹) v := by
      have h := (hasStrictDerivAt_mul_pow PowerCalc.real (v := v) (n := env "n") k₁ (env "c")).log
        k₂.ne'
      refine h.congr_deriv ?_
      have := k₂.ne'
      have := right_ne_zero_of_mul k₂.ne'
      simp only [RealRule.pow_eq]
      field_simp
    refine ⟨⟨k₀, trivial⟩, fun E hE hx => ?_, ⟨hn, k₃⟩, _, hD, mul_ne_zero hn (inv_ne_zero hv), ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "n" (by decide) (by decide)]
      exact ⟨⟨⟨hn, .inr ⟨hc, hz⟩⟩, mul_ne_zero hn k₄⟩, rfl⟩
    · rw [e₂]
      generalize env "c" ^ (env "n")⁻¹ = C at *
      field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, OSR.Rubi.S3_1_1.Helpers.logLin, OSR.Toolkit.Statements.Helpers.integrationRec_v,
      OSR.Toolkit.Statements.Helpers.integrationRec_add,
      OSR.Toolkit.Statements.Helpers.integrationRec_mul,
      OSR.Toolkit.Statements.Helpers.integrationRec_x,
      OSR.Toolkit.Statements.Helpers.integrationRec_ln, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨Hg1, k1, hi1⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c * P.pow x n))⁻¹) 1
      (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c * P.pow x n))⁻¹) 1
      (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨H1, H2⟩, hp3.1⟩, ⟨⟨⟨H1, H2⟩, H3⟩, fun _ => FnDeriv.ln lc H2 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H2) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X3 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_reduction Laws.real .real

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, OSR.Toolkit.Statements.Helpers.logCxn,
      OSR.Toolkit.Statements.Helpers.integration_add,
      OSR.Toolkit.Statements.Helpers.integration_mul, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Toolkit.Statements.Helpers.integration_ln,
      Conds, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Smooth] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H1, H2⟩, fun _ => FnDeriv.ln lc H2 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H2) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  field_simp
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := (rule1_reduction Laws.real .real).noIntegrals

end

end OSR.Rubi.S3_1_1

/-! ## Rules proved by a record with the same or weaker conditions -/

