module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_7.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec120
public import OSR.Toolkit.IntegrationRec20
public import OSR.Toolkit.IntegrationRec21
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_7

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at F = 1, a = 1, c = 1, d = 1, e = 1, f = -1, g = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = -1 (Lean theorems rubi477r33_counterexample_real and rubi477r33_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule35_counterexample_real : ¬ rule35.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule35.conditions rule35.body rule35.result rule35.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "f" then -1 else if s = "F" ∨ s = "a" ∨ s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "g" then 1 else 0) (-1 : ℝ) (by simp [rule35, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule35, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) ⟨rule35.integrals[0]!, by simp [rule35], ?_⟩
  intro h
  simp [rule35, Defined, eval, Interp.real, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] at h <;> norm_num at h

/-- counterexample: at F = 1, a = 1, c = 1, d = 1, e = 1, f = -1, g = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = -1 (Lean theorems rubi477r33_counterexample_real and rubi477r33_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule35_counterexample_complex : ¬ rule35.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule35.conditions rule35.body rule35.result rule35.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "f" then -1 else if s = "F" ∨ s = "a" ∨ s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "g" then 1 else 0) (-1 : ℂ) (by simp [rule35, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule35, Defined, eval, Interp.complex, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec120_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec120_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec120_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) ⟨rule35.integrals[0]!, by simp [rule35], ?_⟩
  intro h
  simp [rule35, Defined, eval, Interp.complex, Toolkit.integrationRec120_iv0, Toolkit.integrationRec120_iv1, Toolkit.integrationRec120_iv2, Toolkit.integrationRec120_iv3, Toolkit.integrationRec120_iv4, Toolkit.integrationRec120_ivm1, Toolkit.integrationRec120_ivm2, Toolkit.integrationRec120_ivm3, Toolkit.integrationRec120_ivm4, Toolkit.integrationRec120_ivm5, Toolkit.integrationRec120_ivm6, Toolkit.integrationRec120_ivm7, Toolkit.integrationRec120_ivm8, Toolkit.integrationRec120_ivm9, Toolkit.integrationRec120_ivm10, Toolkit.integrationRec120_ivm11, Toolkit.integrationRec120_ivm12, Toolkit.integrationRec120_ivnat, Toolkit.integrationRec120_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.7 #26.** -/
theorem expOnePlusCos_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hC : ∀ v, I.cos (2 * v) = 2 * I.cos v ^ 2 - 1) :
    AntiderivRecHolds I "x" rule28.conditions rule28.body rule28.result
      rule28.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rule28])
  have heq := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0))
    (by simp [rule28])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28, Defined, eval, hkn] at h
  have hneg : n < 0 := Toolkit.int_lt hlt hkn 0 (by simpa [Cond.Holds, Defined, eval] using hgt.2.2)
  have hg : env "g" = env "f" := by
    simp [Cond.Holds, Defined, eval] at heq
    linear_combination -heq
  have h2n : I.toInt? (2 * env "n") = some (2 * n) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.integrationRec20_toInt?_val hkn]; push_cast; ring)
  have hid : ∀ w, env "f" + env "g" * I.cos (env "d" + env "e" * w) =
      2 * env "f" * I.cos (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 := by
    intro w
    rw [hg, show env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, hC]
    ring
  have hD : ∀ w, Defined I (Function.update env "x" w) rule28.body →
      env "f" + env "g" * I.cos (env "d" + env "e" * w) ≠ 0 := by
    intro w h
    have h2 := h.2
    simp [Defined, eval, hkn, hneg] at h2
    exact h2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hne := hD w hw
    rw [hid w] at hne
    refine ⟨hw.1, ?_⟩
    simp [Defined, eval, h2n, Toolkit.integrationRec20_toInt?_neg_one]
    intro _ h0
    exact hne (by rw [h0]; ring)
  · have hne := hD t hF.self_of_nhds
    rw [hid t] at hne
    have hf0 : env "f" ≠ 0 := fun h => hne (by rw [h]; ring)
    exact Eventually.of_forall fun _ => by
      simp [rule28, Defined, eval, recEnv, hkn, hf0]
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule28.integrals.map (·.1)) Φ "x" w)
        rule28.result) = fun w => 2 ^ n * env "f" ^ n * Φ "I1" w := by
      funext w
      simp [rule28, eval, recEnv, hkn]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rule28, eval, hkn, h2n, Toolkit.integrationRec20_toInt?_neg_one]
    rw [hid t, zpow_mul, zpow_ofNat, mul_zpow, mul_zpow]
    ring

theorem rule28_real : rule28.Holds .real :=
  expOnePlusCos_holds Interp.real Interp.real_lt_rat fun v => Real.cos_two_mul v

theorem rule28_complex : rule28.Holds .complex :=
  expOnePlusCos_holds Interp.complex Interp.complex_lt_rat fun v => Complex.cos_two_mul v

/-- **4.7.7 #27.** -/
theorem expOneMinusCos_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hC : ∀ v, I.cos (2 * v) = 1 - 2 * I.sin v ^ 2) :
    AntiderivRecHolds I "x" rule29.conditions rule29.body rule29.result
      rule29.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rule29])
  have heq := hc (.eq (.app2 .add (.var "f") (.var "g")) (.int 0))
    (by simp [rule29])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29, Defined, eval, hkn] at h
  have hneg : n < 0 := Toolkit.int_lt hlt hkn 0 (by simpa [Cond.Holds, Defined, eval] using hgt.2.2)
  have hg : env "g" = -env "f" := by
    simp [Cond.Holds, Defined, eval] at heq
    linear_combination heq
  have h2n : I.toInt? (2 * env "n") = some (2 * n) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.integrationRec20_toInt?_val hkn]; push_cast; ring)
  have hid : ∀ w, env "f" + env "g" * I.cos (env "d" + env "e" * w) =
      2 * env "f" * I.sin (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 := by
    intro w
    rw [hg, show env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, hC]
    ring
  have hD : ∀ w, Defined I (Function.update env "x" w) rule29.body →
      env "f" + env "g" * I.cos (env "d" + env "e" * w) ≠ 0 := by
    intro w h
    have h2 := h.2
    simp [Defined, eval, hkn, hneg] at h2
    exact h2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hne := hD w hw
    rw [hid w] at hne
    refine ⟨hw.1, ?_⟩
    simp [Defined, eval, h2n, Toolkit.integrationRec20_toInt?_neg_one]
    intro _ h0
    exact hne (by rw [h0]; ring)
  · have hne := hD t hF.self_of_nhds
    rw [hid t] at hne
    have hf0 : env "f" ≠ 0 := fun h => hne (by rw [h]; ring)
    exact Eventually.of_forall fun _ => by
      simp [rule29, Defined, eval, recEnv, hkn, hf0]
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule29.integrals.map (·.1)) Φ "x" w)
        rule29.result) = fun w => 2 ^ n * env "f" ^ n * Φ "I1" w := by
      funext w
      simp [rule29, eval, recEnv, hkn]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rule29, eval, hkn, h2n, Toolkit.integrationRec20_toInt?_neg_one]
    rw [hid t, zpow_mul, zpow_ofNat, mul_zpow, mul_zpow]
    ring

theorem rule29_real : rule29.Holds .real :=
  expOneMinusCos_holds Interp.real Interp.real_lt_rat fun v => by
    simp only [Interp.real]
    rw [Real.cos_two_mul]; linear_combination 2 * Real.sin_sq_add_cos_sq v

theorem rule29_complex : rule29.Holds .complex :=
  expOneMinusCos_holds Interp.complex Interp.complex_lt_rat fun v => by
    simp only [Interp.complex]
    rw [Complex.cos_two_mul]; linear_combination 2 * Complex.sin_sq_add_cos_sq v

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {α : Type} [Field α] [CharZero α]

theorem iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem ivm1 : intValue? (-1 : α) = some (-1) := by
  simpa using intValue?_intCast (α := α) (-1)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Counterexample** to 4.7.7 #32: at `e = 1` and the other metavariables
`0`, the integrand `0⁰ sin(x)⁰ (0 + 0 cos x)⁰` is defined everywhere, but the
residual integrand `0⁰ tan(x/2)⁰` is not defined at `x = π`. -/
theorem rule34_counterexample_real : ¬ rule34.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule34.conditions rule34.body
    rule34.result rule34.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" then 1 else 0) Real.pi ?_ ?_
    ⟨rule34.integrals[0]!, by simp [rule34], ?_⟩
  · simp [rule34, Cond.Holds, Defined, eval, Interp.real, iv0, iv1, ivm1]
  · exact Eventually.of_forall fun w => by
      simp [rule34, Defined, eval, Interp.real, iv0, iv1, ivm1]
  · have h : Real.cos (Real.pi * 2⁻¹) = 0 := by rw [← div_eq_mul_inv]; exact Real.cos_pi_div_two
    simp [rule34, Defined, eval, Interp.real, iv0, iv1, iv2, ivm1, h]

/-- counterexample: at e = 1 and the other metavariables 0 the conditions hold and the integrand 0⁰ sin(x)⁰ (0 + 0 cos x)⁰ is defined everywhere, but the residual integrand 0⁰ tan(x/2)⁰ is not defined at x = π (Lean theorems rubi477r32_counterexample_real and rubi477r32_counterexample_complex). -/
theorem rule34_counterexample_complex : ¬ rule34.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule34.conditions rule34.body
    rule34.result rule34.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" then 1 else 0) (Real.pi : ℂ) ?_ ?_
    ⟨rule34.integrals[0]!, by simp [rule34], ?_⟩
  · simp [rule34, Cond.Holds, Defined, eval, Interp.complex, iv0, iv1, ivm1]
  · exact Eventually.of_forall fun w => by
      simp [rule34, Defined, eval, Interp.complex, iv0, iv1, ivm1]
  · have h : Complex.cos ((Real.pi : ℂ) * 2⁻¹) = 0 := by
      rw [← div_eq_mul_inv]; exact Complex.cos_pi_div_two
    simp [rule34, Defined, eval, Interp.complex, iv0, iv1, iv2, ivm1, h]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.7 #34**: linearity of the numerator. -/
theorem expLinCosOverSin_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule36, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    rcases hi with rfl | rfl <;> simp only [rule36, Defined, true_and, and_true] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun _ => by simp [rule36, Defined]
  · simp only [rule36, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule36.integrals.map (·.1)) Φ "x" w)
        rule36.result) = fun w => 2 * env "i" * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rule36, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add hΦ.2).congr_deriv ?_
    simp [rule36, eval, Toolkit.integrationRec21_toInt?_neg_one]
    ring

theorem rule36_real : rule36.Holds .real := expLinCosOverSin_holds Interp.real

theorem rule36_complex : rule36.Holds .complex := expLinCosOverSin_holds Interp.complex

/-- **4.7.7 #35**: linearity of the numerator. -/
theorem expLinSinOverCos_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    rcases hi with rfl | rfl <;> simp only [rule37, Defined, true_and, and_true] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun _ => by simp [rule37, Defined]
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule37.integrals.map (·.1)) Φ "x" w)
        rule37.result) = fun w => 2 * env "i" * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rule37, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add hΦ.2).congr_deriv ?_
    simp [rule37, eval, Toolkit.integrationRec21_toInt?_neg_one]
    ring

theorem rule37_real : rule37.Holds .real := expLinSinOverCos_holds Interp.real

theorem rule37_complex : rule37.Holds .complex := expLinSinOverCos_holds Interp.complex

end

end OSR.Rubi.S4_7_7
