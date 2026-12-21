module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec11
public import OSR.Toolkit.IntegrationRec25
public import OSR.Toolkit.IntegrationRec5
public import OSR.Toolkit.IntegrationRec56
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_2StatedQuartic

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_2

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_2_2_2_r17 with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[Multiply[a, Power[d, 2]], 0] (numerically checked) -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_2_r17_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0)]
  priority := 9048
  description := "rubi_1_2_2_2_r17 with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[Multiply[a, Power[d, 2]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = 1, d = 1, m = 4 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1222r19_counterexample_real and rubi1222r19_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule28_counterexample_real : ¬ rule28.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule28.conditions rule28.body rule28.result rule28.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "d" then 1 else if s = "m" then 4 else 0) (1 : ℝ) (by simp [rule28, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec11_iv0, Toolkit.integrationRec11_iv1, Toolkit.integrationRec11_iv2, Toolkit.integrationRec11_iv3, Toolkit.integrationRec11_iv4, Toolkit.integrationRec11_ivm1, Toolkit.integrationRec11_ivm2, Toolkit.integrationRec11_ivm3, Toolkit.integrationRec11_ivnat, Toolkit.integrationRec11_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec11_iv2, Toolkit.integrationRec11_ivm6, Toolkit.integrationRec11_ivex2, Toolkit.integrationRec11_ivexm6, Toolkit.integrationRec11_ivexm1, Toolkit.integrationRec11_ivexm4])
    (Eventually.of_forall fun w => by simp [rule28, Defined, eval, Interp.real, Toolkit.integrationRec11_iv0, Toolkit.integrationRec11_iv1, Toolkit.integrationRec11_iv2, Toolkit.integrationRec11_iv3, Toolkit.integrationRec11_iv4, Toolkit.integrationRec11_ivm1, Toolkit.integrationRec11_ivm2, Toolkit.integrationRec11_ivm3, Toolkit.integrationRec11_ivnat, Toolkit.integrationRec11_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec11_iv2, Toolkit.integrationRec11_ivm6, Toolkit.integrationRec11_ivex2, Toolkit.integrationRec11_ivexm6, Toolkit.integrationRec11_ivexm1, Toolkit.integrationRec11_ivexm4])
    (fun h w => w * (((rule28.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "d" then 1 else if s = "m" then 4 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule28, Defined, eval, Interp.real, Toolkit.integrationRec11_iv0, Toolkit.integrationRec11_iv1, Toolkit.integrationRec11_iv2, Toolkit.integrationRec11_iv3, Toolkit.integrationRec11_iv4, Toolkit.integrationRec11_ivm1, Toolkit.integrationRec11_ivm2, Toolkit.integrationRec11_ivm3, Toolkit.integrationRec11_ivnat, Toolkit.integrationRec11_ivneg, Toolkit.integrationRec11_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = 1, d = 1, m = 4 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1222r19_counterexample_real and rubi1222r19_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule28_counterexample_complex : ¬ rule28.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule28.conditions rule28.body rule28.result rule28.integrals
  have hq : ∀ᶠ w in 𝓝 (1 : ℂ), 1 + w ^ 2 ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => 1 + w ^ 2) 1 := by fun_prop
    exact hc.eventually_ne (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "b" ∨ s = "d" then 1 else if s = "m" then 4 else 0) (1 : ℂ) (by simp [rule28, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_ivm6, Toolkit.integrationRec25_ivex2, Toolkit.integrationRec25_ivexm6, Toolkit.integrationRec25_ivexm1, Toolkit.integrationRec25_ivexm4])
    (by filter_upwards [hq] with w hw2; simp [rule28, Defined, eval, Interp.complex, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg, hw2])
    (fun h w => w * (((rule28.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "b" ∨ s = "d" then 1 else if s = "m" then 4 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule28, Defined, eval, Interp.complex, Toolkit.integrationRec25_iv0, Toolkit.integrationRec25_iv1, Toolkit.integrationRec25_iv2, Toolkit.integrationRec25_iv3, Toolkit.integrationRec25_iv4, Toolkit.integrationRec25_ivm1, Toolkit.integrationRec25_ivm2, Toolkit.integrationRec25_ivm3, Toolkit.integrationRec25_ivnat, Toolkit.integrationRec25_ivneg, Toolkit.integrationRec25_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = -2, d = 1, m = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1222r17_counterexample_real and rubi1222r17_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule26_counterexample_real : ¬ rule26.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule26.conditions rule26.body rule26.result rule26.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "m" then -2 else if s = "d" then 1 else 0) (1 : ℝ) (by simp [rule26, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule26, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule26.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "m" then -2 else if s = "d" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule26, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule26, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = -2, d = 1, m = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1222r17_counterexample_real and rubi1222r17_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule26_counterexample_complex : ¬ rule26.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule26.conditions rule26.body rule26.result rule26.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "m" then -2 else if s = "d" then 1 else 0) (1 : ℂ) (by simp [rule26, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule26, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rule26.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "m" then -2 else if s = "d" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule26, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule26, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.2 #17** with `a d (m + 1) ≠ 0` and `a d² ≠ 0`: `(a + b x² + c x⁴) - x² (b + c x²) = a`. -/
theorem rubi1222r17Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule26_nondegenerate.conditions rule26_nondegenerate.body rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "a" * env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : env "a" * env "d" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec56_toInt?_two] using h
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule26_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, hkm] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hk0 : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkm2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule26_nondegenerate.body →
      env "d" * w ≠ 0 ∧ (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0 := by
    intro w h
    simp [rule26_nondegenerate, Defined, eval, hkm, Toolkit.integrationRec56_toInt?_two, Toolkit.integrationRec56_toInt?_four, Toolkit.integrationRec56_toInt?_neg_one] at h
    have h1 := h.1 (by omega)
    refine ⟨?_, ?_⟩ <;> first | exact h.2 | (simp only [ne_eq, mul_eq_zero, not_or]; tauto) | tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hd0, hQ0⟩ := hD w hw
    have hd0' := hd0
    simp only [ne_eq, mul_eq_zero, not_or] at hd0'
    simp [Defined, eval, hkm2, Toolkit.integrationRec56_toInt?_two, Toolkit.integrationRec56_toInt?_four, Toolkit.integrationRec56_toInt?_neg_one, hd0', hQ0]
    first | done | omega | tauto
  · filter_upwards [hF] with w hw
    obtain ⟨hd0, hQ0⟩ := hD w hw
    have hd0' := hd0
    simp only [ne_eq, mul_eq_zero, not_or] at hd0'
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true] at hW1' hW2'
    simp [rule26_nondegenerate, Defined, eval, recEnv, hkm1, Toolkit.integrationRec56_toInt?_two, Toolkit.integrationRec56_toInt?_neg_one, hd0']
    first | done | tauto | simp_all
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (k + 2) * (env "b" + env "c" * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹) t := by
      convert hΦ using 1
      simp [eval, hkm2, Toolkit.integrationRec56_toInt?_two, Toolkit.integrationRec56_toInt?_four, Toolkit.integrationRec56_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rule26_nondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ := by
      simp [rule26_nondegenerate, eval, hkm, Toolkit.integrationRec56_toInt?_two, Toolkit.integrationRec56_toInt?_four, Toolkit.integrationRec56_toInt?_neg_one]
    set u1 := (env "a" * env "d" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "a" * env "d" ^ 2)⁻¹ with hu2_def
    have hU1 : env "a" * env "d" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "a" * env "d" ^ 2 * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (rule26_nondegenerate.integrals.map (·.1)) Φ "x" w) rule26_nondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * u1 + -1 * u2 * Φ "I1" w := by
      funext w
      simp [rule26_nondegenerate, eval, recEnv, hkm1, Toolkit.integrationRec56_toInt?_two, Toolkit.integrationRec56_toInt?_neg_one, hu1_def, hu2_def]
      try ring
    rw [hfun, hEF]
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl ht.1)) ((hasDerivAt_id' t).const_mul (env "d"))).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hFs : (env "d" * t) ^ (k + 2) = (env "d" * t) ^ k * (env "d" * t) ^ 2 := by
      rw [zpow_add₀ ht.1]; norm_cast
    rw [hFs]
    have hA : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    generalize (env "d" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ = Ai at hA ⊢
    clear_value u1 u2
    simp only [hm] at hU1 ⊢
    push_cast
    linear_combination C * ((-(((k : 𝕜) + 1) * env "d" * u1)) * hA +
      (Ai * (1 + t ^ 2 * (env "b" + env "c" * t ^ 2) * env "d" ^ 2 * u2)) * hU1 +
      (-(Ai * t ^ 2 * (env "b" + env "c" * t ^ 2) * (((k : 𝕜) + 1) * env "d" * u1))) * hU2)

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real :=
  rubi1222r17Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule26_nondegenerate_complex : rule26_nondegenerate.Holds .complex :=
  rubi1222r17Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.2 #33 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule33_fractional_counterexample_real : ¬rule33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule33 h (by simp [rule33, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [rule33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule33, h0, h0.ne', pow_pos h0 2])
  real_defined [rule33] at hΦ

/-- 1.2.2.2 #26 fails over `ℝ` at `b = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule32_fractional_counterexample_real : ¬rule32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule32 h (by simp [rule32, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then 5 else 1)
    (by real_defined [rule32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule32, h0, h0.ne', pow_pos h0 2])
  real_defined [rule32] at hΦ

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

/-- 1.2.2.2 #3 fails over `ℝ` at `a = 0` and `b = 0`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule3_fractional_counterexample_real : ¬listRule3.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    listRule3 h
    (fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [listRule3, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule3, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule3, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.2 #4 fails over `ℝ` at `a = 0` and `b = 0`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule4_fractional_counterexample_real : ¬listRule4.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    listRule4 h
    (fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [listRule4, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule4, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule4, S1_2.halves, S1_2.rats] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.2 #r1222c31: factoring the quartic over `ℝ`. -/
theorem rule31_fractional_real : rule31.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule31.conditions
    rule31.body rule31.result
      rule31.integrals
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, S1.section1StatedFactoring_def_r, S1.lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, -, hd⟩ := hcs
  obtain ⟨c0, hq, hr, hf⟩ := quartic hd
  have hs : ∀ᶠ x in 𝓝 t, 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m + -1 = k := h1.mono fun x h => by
    simpa using shift_r (-1) h
  have hA : ∀ᶠ x in 𝓝 t, √(a * c⁻¹) + -(√(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x) + x ^ 2 ≠ 0 ∧
      √(a * c⁻¹) + √(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x + x ^ 2 ≠ 0 := by
    filter_upwards [h2] with x h
    have h := ne_of id h
    rw [hf] at h
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
  have r0 := (Real.sqrt_pos.2 hr).ne'
  refine ⟨⟨⟨hs, ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl
    h.1⟩,
    hs, ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.2⟩,
      fun Φ i1 i2 => ⟨⟨⟨⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, Or.inl ⟨c0, r0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  obtain ⟨n1, n2⟩ := hA.self_of_nhds
  have t0 := S1.ne_def h1.self_of_nhds
  have hp : PowerExt.real.pow t m = PowerExt.real.pow t (m + -1) * t ^ 1 :=
    PowerCalc.real.pow_eq (p := m + -1) 1 t0 (by push_cast; ring)
  rw [hp, hf]
  generalize √(2 * √(a * c⁻¹) + -(b * c⁻¹)) = r at *
  generalize √(a * c⁻¹) = q at *
  generalize PowerExt.real.pow t (m + -1) = W
  clear i1 i2 hf hA
  generalize hX : q + -(r * t) + t ^ 2 = X at *
  generalize hY : q + r * t + t ^ 2 = Y at *
  field_simp
  rw [← hX, ← hY]
  ring

/-- 1.2.2.2 #r1222c30: factoring the quartic over `ℝ`. -/
theorem rule30_fractional_real : rule30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule30.conditions
    rule30.body rule30.result
      rule30.integrals
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow4, S1.section1StatedFactoring_def_r, S1.lt_r, root_r, rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, -, hd⟩ := hcs
  obtain ⟨c0, hq, hr, hf⟩ := quartic hd
  have hs : ∀ᶠ x in 𝓝 t, 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m + -3 = k := h1.mono fun x h => by
    simpa using shift_r (-3) h
  have hA : ∀ᶠ x in 𝓝 t, √(a * c⁻¹) + -(√(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x) + x ^ 2 ≠ 0 ∧
      √(a * c⁻¹) + √(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x + x ^ 2 ≠ 0 := by
    filter_upwards [h2] with x h
    have h := ne_of id h
    rw [hf] at h
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
  have r0 := (Real.sqrt_pos.2 hr).ne'
  refine ⟨⟨⟨⟨hs, ⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩,
    ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.2⟩,
    ⟨hs, ⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩,
      ⟨⟨Or.inl c0, hq⟩, ⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, hA.mono fun x h => Or.inl h.1⟩, fun Φ
      i1 i2 => ⟨⟨⟨⟨⟨Or.inl c0, hq⟩, Or.inl c0⟩, hr.le⟩, Or.inl ⟨c0, r0⟩⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  obtain ⟨n1, n2⟩ := hA.self_of_nhds
  have t0 := S1.ne_def h1.self_of_nhds
  have hp : PowerExt.real.pow t m = PowerExt.real.pow t (m + -3) * t ^ 3 :=
    PowerCalc.real.pow_eq (p := m + -3) 3 t0 (by push_cast; ring)
  rw [hp, hf]
  generalize √(2 * √(a * c⁻¹) + -(b * c⁻¹)) = r at *
  generalize √(a * c⁻¹) = q at *
  generalize PowerExt.real.pow t (m + -3) = W
  clear i1 i2 hf hA
  generalize hX : q + -(r * t) + t ^ 2 = X at *
  generalize hY : q + r * t + t ^ 2 = Y at *
  field_simp
  rw [← hX, ← hY]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #2: rewriting as the same integral. -/
theorem rubi1222r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule2.conditions
      listRule2.body listRule2.result
      listRule2.integrals := by
  intro env hcs t hF
  simp [listRule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule2_fractional_real : listRule2.HoldsF .real :=
  rubi1222r2_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule2_fractional_complex : listRule2.HoldsF .complex :=
  rubi1222r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1222r4` with the conditions `a ≠ 0` and `p + 1 ≠ 0`. -/
def listRule4_nondegenerate : CRule :=
  { listRule4 with
    id := listRule4.id ++ "_nondegenerate"
    conditions := listRule4.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.app2 .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #4: closed form. -/
theorem rubi1222r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule4_nondegenerate.conditions
      listRule4_nondegenerate.body
        listRule4_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule4_nondegenerate, listRule4, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, he2, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hbb.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : 2 * p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem listRule4_nondegenerate_fractional_real : listRule4_nondegenerate.HoldsF .real :=
  rubi1222r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule4_nondegenerate_fractional_complex : listRule4_nondegenerate.HoldsF
  .complex :=
  rubi1222r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pos_of_root {u : ℝ} (h : √u ≠ 0) : 0 < u :=
  Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg u) h.symm)

theorem split_b {a b c x : ℝ} (hc : c < 0) (hd : 0 < b ^ 2 + -(4 * a * c))
    (h : 0 < a + b * x ^ 2 + c * x ^ 4) :
    0 < b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2 ∧
    0 < -b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2) ∧
    √(b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2) *
      √(-b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2)) =
      2 * √(-c) * √(a + b * x ^ 2 + c * x ^ 4) := by
  have hq := Real.sqrt_pos.2 hd
  have hq2 := Real.sq_sqrt hd.le
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have e : (b + q + 2 * c * x ^ 2) * (-b + q + -(2 * c * x ^ 2)) =
      2 ^ 2 * (-c) * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination hq2
  have hc' : 0 < -c := by linarith
  obtain ⟨h1, h2⟩ := Toolkit.section1_2_2StatedQuartic_both_pos (by rw [e]; positivity) (by linarith :
    0 < (b + q + 2 * c * x ^ 2) + (-b + q + -(2 * c * x ^ 2)))
  refine ⟨h1, h2, ?_⟩
  rw [← Real.sqrt_mul h1.le, e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- 1.2.2.2 #28: the square root of the quartic is a product of two square roots. -/
theorem rule34_fractional_real : rule34.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule34.conditions
    rule34.body rule34.result
      rule34.integrals
  intro env hcs t hF
  simp [rule34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [S1_2_2.pow4, S1_2_2.def_r, S1_2_2.lt_r, S1_2_2.root_r, S1_2_2.rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => pos_of_root (S1_2_2.ne_of id h)
  have hs := hp.mono fun x h => split_b hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs] with x h
    exact Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  rw [he]
  field_simp

/-- 1.2.2.2 #30: the integrand is a combination of the two integrands. -/
theorem rule36_fractional_real : rule36.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule36.conditions
    rule36.body rule36.result
      rule36.integrals
  intro env hcs t hF
  simp [rule36, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [S1_2_2.pow4, S1_2_2.def_r, S1_2_2.lt_r, S1_2_2.root_r, S1_2_2.rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc⟩ := hcs
  have c0 := hc.ne'
  refine ⟨⟨⟨h1, h2⟩, hd.le, h1, h2⟩, fun Φ i1 i2 => ⟨⟨hd.le, Or.inl c0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := S1_2_2.ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  field_simp
  ring

/-- 1.2.2.2 #29: the integrand is a combination of the two integrands. -/
theorem rule35_fractional_real : rule35.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule35.conditions
    rule35.body rule35.result
      rule35.integrals
  intro env hcs t hF
  simp [rule35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [S1_2_2.pow4, S1_2_2.def_r, S1_2_2.lt_r, S1_2_2.root_r, S1_2_2.rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ⟨ha, hl⟩, -⟩ := hcs
  have a0 : a ≠ 0 := S1_2_2.ne_of id ha
  have q0 : √(c * a⁻¹) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  refine ⟨⟨⟨h1, h2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩, fun Φ i1 i2 =>
    ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := S1_2_2.ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(c * a⁻¹) = q at *
  field_simp
  ring

/-- 1.2.2.2 #35: the integrand is a combination of the two integrands. -/
theorem rule41_fractional_real : rule41.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule41.conditions
    rule41.body rule41.result
      rule41.integrals
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [S1_2_2.pow4, S1_2_2.def_r, S1_2_2.lt_r, S1_2_2.root_r, S1_2_2.rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ha, hl⟩ := hcs
  have a0 : a ≠ 0 := S1_2_2.ne_of id ha
  have q0 : √(c * a⁻¹) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  refine ⟨⟨⟨h1, h2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩, fun Φ i1 i2 =>
    ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := S1_2_2.ne_of id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(c * a⁻¹) = q at *
  field_simp
  ring

/-- 1.2.2.2 #23: the integrand is half the difference of the two integrands. -/
theorem rule29_fractional_real : rule29.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule29.conditions
    rule29.body rule29.result
      rule29.integrals
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [S1_2_2.pow4, S1_2_2.def_r, S1_2_2.lt_r, S1_2_2.root_r, S1_2_2.rootDef_r] at *
  have h1 := hF
  obtain ⟨-, hl⟩ := hcs
  have c0 := right_ne_zero_of_mul hl.ne'
  have hr : 0 ≤ a * c⁻¹ := by
    have e : a * c⁻¹ = a * c * (c⁻¹) ^ 2 := by field_simp
    rw [e]
    positivity
  refine ⟨⟨⟨Or.inl c0, hr⟩, h1⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  ring

end

end OSR.Rubi.S1_2_2_2
