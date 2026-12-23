module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C4.S4_1_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_9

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_9_r29 with non-degeneracy conditions (numerically checked) -/
def rule45_nondegenerate : CRule where
  id := "integration.rubi_4_1_9_r29_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13004
  description := "RUBI 4.1.9 #29"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:29" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#29"

/-- integration.rubi_4_1_9_r30 with non-degeneracy conditions (numerically checked) -/
def rule46_nondegenerate : CRule where
  id := "integration.rubi_4_1_9_r30_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13095
  description := "RUBI 4.1.9 #30"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:30" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#30"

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

theorem rule45_nondegenerate_real : rule45_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule45_nondegenerate.conditions rule45_nondegenerate.body
    rule45_nondegenerate.result rule45_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule45_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule45_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule45_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule45_nondegenerate.body →
      (l < 0 → env "a" + env "b" * Real.sin (env "d" + env "e" * w) + env "c" *
          Real.sin (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule45_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Real.sin (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Real.sin (env "d" + env "e" * w) + env "c" *
          Real.sin (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQw := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Real.sin (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Real.sin (env "d" + env "e" * w) + env "c" *
            Real.sin (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule45_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Real.sin (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Real.sin (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule45_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule45_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule45_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule45_nondegenerate.body =
        (env "A" + env "B" * Real.sin (env "d" + env "e" * t)) *
            (env "a" + env "b" * Real.sin (env "d" + env "e" * t) + env "c" *
            Real.sin (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule45_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Real.sin (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Real.sin (env "d" + env "e" * t) + env "c" *
            Real.sin (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule45_nondegenerate_complex : rule45_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule45_nondegenerate.conditions rule45_nondegenerate.body
    rule45_nondegenerate.result rule45_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule45_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule45_nondegenerate, Defined, eval, Interp.complex, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule45_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule45_nondegenerate.body →
      (l < 0 → env "a" + env "b" * Complex.sin (env "d" + env "e" * w) + env "c" *
          Complex.sin (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule45_nondegenerate, Defined, eval, Interp.complex, hkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Complex.sin (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Complex.sin (env "d" + env "e" * w) + env "c" *
          Complex.sin (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQw := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Complex.sin (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Complex.sin (env "d" + env "e" * w) + env "c" *
            Complex.sin (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule45_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Complex.sin (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Complex.sin (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule45_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule45_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule45_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule45_nondegenerate.body =
        (env "A" + env "B" * Complex.sin (env "d" + env "e" * t)) *
            (env "a" + env "b" * Complex.sin (env "d" + env "e" * t) + env "c" *
            Complex.sin (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule45_nondegenerate, eval, Interp.complex, hkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Complex.sin (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Complex.sin (env "d" + env "e" * t) + env "c" *
            Complex.sin (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule46_nondegenerate_real : rule46_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule46_nondegenerate.conditions rule46_nondegenerate.body
    rule46_nondegenerate.result rule46_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule46_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule46_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule46_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule46_nondegenerate.body →
      (l < 0 → env "a" + env "b" * Real.cos (env "d" + env "e" * w) + env "c" *
          Real.cos (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule46_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Real.cos (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Real.cos (env "d" + env "e" * w) + env "c" *
          Real.cos (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQw := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Real.cos (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Real.cos (env "d" + env "e" * w) + env "c" *
            Real.cos (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule46_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Real.cos (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Real.cos (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule46_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule46_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule46_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule46_nondegenerate.body =
        (env "A" + env "B" * Real.cos (env "d" + env "e" * t)) *
            (env "a" + env "b" * Real.cos (env "d" + env "e" * t) + env "c" *
            Real.cos (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule46_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Real.cos (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Real.cos (env "d" + env "e" * t) + env "c" *
            Real.cos (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule46_nondegenerate_complex : rule46_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule46_nondegenerate.conditions rule46_nondegenerate.body
    rule46_nondegenerate.result rule46_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule46_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule46_nondegenerate, Defined, eval, Interp.complex, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule46_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule46_nondegenerate.body →
      (l < 0 → env "a" + env "b" * Complex.cos (env "d" + env "e" * w) + env "c" *
          Complex.cos (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule46_nondegenerate, Defined, eval, Interp.complex, hkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Complex.cos (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Complex.cos (env "d" + env "e" * w) + env "c" *
          Complex.cos (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hQw := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Complex.cos (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Complex.cos (env "d" + env "e" * w) + env "c" *
            Complex.cos (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule46_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Complex.cos (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Complex.cos (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule46_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule46_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule46_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule46_nondegenerate.body =
        (env "A" + env "B" * Complex.cos (env "d" + env "e" * t)) *
            (env "a" + env "b" * Complex.cos (env "d" + env "e" * t) + env "c" *
            Complex.cos (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule46_nondegenerate, eval, Interp.complex, hkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Complex.cos (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Complex.cos (env "d" + env "e" * t) + env "c" *
            Complex.cos (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := I.sin (d + e * x)) (e := 2 * n) (r := P.pow (I.sin
      (d + e * x)) n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.int_pow (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H11 ⊢
  have hn2 : 2 * P.pow (I.sin (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
        (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) * ((2 * P.pow (I.sin
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow
      (I.sin (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
          (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.sin (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.int_pow (v := b + 2 * c * P.pow (I.sin (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.sin (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.sin (d + e * x)) n = (2 * P.pow (I.sin
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_linear Laws.real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_linear Laws.complex

theorem rule28_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := I.cos (d + e * x)) (e := 2 * n) (r := P.pow (I.cos
      (d + e * x)) n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.int_pow (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H11 ⊢
  have hn2 : 2 * P.pow (I.cos (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
        (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) * ((2 * P.pow (I.cos
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow
      (I.cos (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
          (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.cos (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.int_pow (v := b + 2 * c * P.pow (I.cos (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.cos (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.cos (d + e * x)) n = (2 * P.pow (I.cos
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_linear Laws.real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_linear Laws.complex

theorem rule37_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := I.sin (d + e * x)) (e := 2 * n) (r := P.pow (I.sin
      (d + e * x)) n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.int_pow (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H11 ⊢
  have hn2 : 2 * P.pow (I.sin (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
        (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) * ((2 * P.pow (I.sin
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow
      (I.sin (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
          (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.sin (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.int_pow (v := b + 2 * c * P.pow (I.sin (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.sin (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.sin (d + e * x)) n = (2 * P.pow (I.sin
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_linear Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_linear Laws.complex

theorem rule38_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := I.cos (d + e * x)) (e := 2 * n) (r := P.pow (I.cos
      (d + e * x)) n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.int_pow (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H11 ⊢
  have hn2 : 2 * P.pow (I.cos (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
        (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) * ((2 * P.pow (I.cos
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow
      (I.cos (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
          (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.cos (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.int_pow (v := b + 2 * c * P.pow (I.cos (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.cos (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.cos (d + e * x)) n = (2 * P.pow (I.cos
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_linear Laws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_linear Laws.complex

end

end OSR.Rubi.S4_1_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_9.rule45_complex : OSR.Rubi.S4_1_9.rule45.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_9.rule45_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_9.rule45, OSR.Rubi.S4_1_9.rule45_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule45])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_1_9.rule45])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule45])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule45])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h1
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.complex] at h0 h2 h3 ⊢ <;>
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
    OSR.Rubi.S4_1_9.rule45_nondegenerate_complex

theorem OSR.Rubi.S4_1_9.rule45_real : OSR.Rubi.S4_1_9.rule45.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_9.rule45_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_9.rule45, OSR.Rubi.S4_1_9.rule45_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule45])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_1_9.rule45])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule45])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule45])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h1
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_9.rule45_nondegenerate_real

theorem OSR.Rubi.S4_1_9.rule46_complex : OSR.Rubi.S4_1_9.rule46.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_9.rule46_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_9.rule46, OSR.Rubi.S4_1_9.rule46_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule46])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_1_9.rule46])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule46])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule46])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h1
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.complex] at h0 h2 h3 ⊢ <;>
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
    OSR.Rubi.S4_1_9.rule46_nondegenerate_complex

theorem OSR.Rubi.S4_1_9.rule46_real : OSR.Rubi.S4_1_9.rule46.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_9.rule46_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_9.rule46, OSR.Rubi.S4_1_9.rule46_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule46])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_1_9.rule46])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule46])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_9.rule46])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h1
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_9.rule46_nondegenerate_real
