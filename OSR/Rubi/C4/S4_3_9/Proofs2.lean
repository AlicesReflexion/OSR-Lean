module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.C4.S4_3_9.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_9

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_3_9_r19 with non-degeneracy conditions (numerically checked) -/
def rule27_nondegenerate : CRule where
  id := "integration.rubi_4_3_9_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 12920
  description := "RUBI 4.3.9 #19"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:19" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#19"

/-- integration.rubi_4_3_9_r20 with non-degeneracy conditions (numerically checked) -/
def rule28_nondegenerate : CRule where
  id := "integration.rubi_4_3_9_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13501
  description := "RUBI 4.3.9 #20"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:20" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#20"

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

theorem rule27_nondegenerate_real : rule27_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule27_nondegenerate.conditions rule27_nondegenerate.body
    rule27_nondegenerate.result rule27_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule27_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule27_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule27_nondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * Real.tan (env "d" + env "e" * w) + env "c" *
          Real.tan (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule27_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Real.tan (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Real.tan (env "d" + env "e" * w) + env "c" *
          Real.tan (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Real.tan (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Real.tan (env "d" + env "e" * w) + env "c" *
            Real.tan (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule27_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Real.tan (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Real.tan (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule27_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule27_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule27_nondegenerate.body =
        (env "A" + env "B" * Real.tan (env "d" + env "e" * t)) *
            (env "a" + env "b" * Real.tan (env "d" + env "e" * t) + env "c" *
            Real.tan (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule27_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Real.tan (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Real.tan (env "d" + env "e" * t) + env "c" *
            Real.tan (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule27_nondegenerate_complex : rule27_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule27_nondegenerate.conditions rule27_nondegenerate.body
    rule27_nondegenerate.result rule27_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule27_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule27_nondegenerate, Defined, eval, Interp.complex, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule27_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule27_nondegenerate.body →
      Complex.cos (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * Complex.tan (env "d" + env "e" * w) + env "c" *
          Complex.tan (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule27_nondegenerate, Defined, eval, Interp.complex, hkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Complex.tan (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Complex.tan (env "d" + env "e" * w) + env "c" *
          Complex.tan (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Complex.tan (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Complex.tan (env "d" + env "e" * w) + env "c" *
            Complex.tan (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule27_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rule27_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Complex.tan (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Complex.tan (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule27_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule27_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule27_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule27_nondegenerate.body =
        (env "A" + env "B" * Complex.tan (env "d" + env "e" * t)) *
            (env "a" + env "b" * Complex.tan (env "d" + env "e" * t) + env "c" *
            Complex.tan (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule27_nondegenerate, eval, Interp.complex, hkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Complex.tan (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Complex.tan (env "d" + env "e" * t) + env "c" *
            Complex.tan (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule28_nondegenerate_real : rule28_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
    rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule28_nondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * Real.cot (env "d" + env "e" * w) + env "c" *
          Real.cot (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Real.cot (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Real.cot (env "d" + env "e" * w) + env "c" *
          Real.cot (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Real.cot (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Real.cot (env "d" + env "e" * w) + env "c" *
            Real.cot (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.real, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule28_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Real.cot (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Real.cot (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e2p]
    have hfun : (fun w => eval Interp.real (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule28_nondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule28_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval Interp.real (Function.update env "x" t) rule28_nondegenerate.body =
        (env "A" + env "B" * Real.cot (env "d" + env "e" * t)) *
            (env "a" + env "b" * Real.cot (env "d" + env "e" * t) + env "c" *
            Real.cot (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule28_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Real.cot (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Real.cot (env "d" + env "e" * t) + env "c" *
            Real.cot (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rule28_nondegenerate_complex : rule28_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
    rule28_nondegenerate.result rule28_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rule28_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rule28_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule28_nondegenerate.body →
      Complex.sin (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * Complex.cot (env "d" + env "e" * w) + env "c" *
          Complex.cot (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rule28_nondegenerate, Defined, eval, Interp.complex, hkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Complex.cot (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Complex.cot (env "d" + env "e" * w) + env "c" *
          Complex.cot (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Complex.cot (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Complex.cot (env "d" + env "e" * w) + env "c" *
            Complex.cot (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, Interp.complex, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rule28_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rule28_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Complex.cot (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Complex.cot (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, e2p]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule28_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule28_nondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule28_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval Interp.complex (Function.update env "x" t) rule28_nondegenerate.body =
        (env "A" + env "B" * Complex.cot (env "d" + env "e" * t)) *
            (env "a" + env "b" * Complex.cot (env "d" + env "e" * t) + env "c" *
            Complex.cot (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rule28_nondegenerate, eval, Interp.complex, hkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Complex.cot (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Complex.cot (env "d" + env "e" * t) + env "c" *
            Complex.cot (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

end OSR.Rubi.S4_3_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_3_9.rule27_complex : OSR.Rubi.S4_3_9.rule27.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_3_9.rule27_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_3_9.rule27, OSR.Rubi.S4_3_9.rule27_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule27])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_9.rule27])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule27])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule27])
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
    OSR.Rubi.S4_3_9.rule27_nondegenerate_complex

theorem OSR.Rubi.S4_3_9.rule27_real : OSR.Rubi.S4_3_9.rule27.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_9.rule27_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_3_9.rule27, OSR.Rubi.S4_3_9.rule27_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule27])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_9.rule27])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule27])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule27])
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
    OSR.Rubi.S4_3_9.rule27_nondegenerate_real

theorem OSR.Rubi.S4_3_9.rule28_complex : OSR.Rubi.S4_3_9.rule28.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_3_9.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_3_9.rule28, OSR.Rubi.S4_3_9.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule28])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_9.rule28])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule28])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule28])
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
    OSR.Rubi.S4_3_9.rule28_nondegenerate_complex

theorem OSR.Rubi.S4_3_9.rule28_real : OSR.Rubi.S4_3_9.rule28.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_9.rule28_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_3_9.rule28, OSR.Rubi.S4_3_9.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule28])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_3_9.rule28])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule28])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_3_9.rule28])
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
    OSR.Rubi.S4_3_9.rule28_nondegenerate_real
