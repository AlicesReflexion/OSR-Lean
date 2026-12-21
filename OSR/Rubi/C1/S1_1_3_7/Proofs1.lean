module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec110
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec110_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec110_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_1_3_7_r5 with NeQ[b, 0]; NeQ[B, 0] -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_7_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "B") (.int 3)) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.var "A") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "B")) (.var "x"))) (.app2 .mul (.pow (.var "B") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  independent := ["a", "b", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "B") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "A") (.int 3)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 9281
  description := "rubi_1_1_3_7_r5 with NeQ[b, 0]; NeQ[B, 0]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem zpow_succ_of (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

theorem rubi1137r5Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule11_nondegenerate.conditions rule11_nondegenerate.body rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "B") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "A") (.int 3)))) (.int 0)) (by simp [rule11_nondegenerate])
  have h3 : I.toInt? (3 : 𝕜) = some 3 := (I.toInt?_eq _ _).2 (by simp)
  simp [Cond.Holds, Defined, eval, h3] at heq
  have hb : env "b" ≠ 0 := by have h := hc (.ne (.var "b") (.int 0)) (by simp [rule11_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hB : env "B" ≠ 0 := by have h := hc (.ne (.var "B") (.int 0)) (by simp [rule11_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hid : ∀ w : 𝕜, env "B" ^ 3 * (env "a" + env "b" * w ^ 3) = env "b" * (env "A" + env "B" * w) * (env "A" ^ 2 + -1 * env "A" * env "B" * w + env "B" ^ 2 * w ^ 2) := by
    intro w; linear_combination heq
  have hPne : ∀ w : 𝕜, (env "a" + env "b" * w ^ 3) ≠ 0 → (env "A" ^ 2 + -1 * env "A" * env "B" * w + env "B" ^ 2 * w ^ 2) ≠ 0 := by
    intro w h hP
    apply h
    have : env "B" ^ 3 * (env "a" + env "b" * w ^ 3) = 0 := by rw [hid w, hP, mul_zero]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h1) hB
    · exact h1
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule11_nondegenerate.body → (env "a" + env "b" * w ^ 3) ≠ 0 := by
    intro w h
    simp [rule11_nondegenerate, Defined, eval, h3, Toolkit.integrationRec110_toInt?_neg_one] at h
    first | exact h | exact h.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hP := hPne w (hBody w hw)
    simp [Defined, eval, Toolkit.integrationRec110_toInt?_two, Toolkit.integrationRec110_toInt?_neg_one]
    intro h; apply hP; linear_combination h
  · exact Eventually.of_forall fun w => by simp [rule11_nondegenerate, Defined, eval, recEnv, h3, Toolkit.integrationRec110_toInt?_neg_one, hb]
  · simp only [rule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 := hBody t hF.self_of_nhds
    have hP0 := hPne t hQ0
    have hΦ' : HasDerivAt (Φ "I1") (1 * (env "A" ^ 2 + -1 * env "A" * env "B" * t + env "B" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Toolkit.integrationRec110_toInt?_two, Toolkit.integrationRec110_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) rule11_nondegenerate.body = (env "A" + env "B" * t) * (env "a" + env "b" * t ^ 3)⁻¹ := by
      simp [rule11_nondegenerate, eval, h3, Toolkit.integrationRec110_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule11_nondegenerate.integrals.map (·.1)) Φ "x" w) rule11_nondegenerate.result) =
        fun w => env "B" ^ 3 * (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule11_nondegenerate, eval, recEnv, h3, Toolkit.integrationRec110_toInt?_neg_one]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have k := hid t
    generalize (env "A" ^ 2 + -1 * env "A" * env "B" * t + env "B" ^ 2 * t ^ 2) = Pv at hP0 k ⊢
    generalize (env "a" + env "b" * t ^ 3) = Qv at hQ0 k ⊢
    field_simp
    first | linear_combination k | linear_combination -k | linear_combination (-1) * k

theorem rule11_nondegenerate_real : rule11_nondegenerate.Holds .real := rubi1137r5Nondeg_holds Interp.real

theorem rule11_nondegenerate_complex : rule11_nondegenerate.Holds .complex := rubi1137r5Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1137r5_counterexample_real and rubi1137r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule11_counterexample_real : ¬ rule11.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule11.conditions rule11.body rule11.result rule11.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" then 1 else 0) (1 : ℝ) (by simp [rule11, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule11, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule11.integrals[0]!, by simp [rule11], ?_⟩
  intro h
  simp [rule11, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at a = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1137r5_counterexample_real and rubi1137r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule11_counterexample_complex : ¬ rule11.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule11.conditions rule11.body rule11.result rule11.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" then 1 else 0) (1 : ℂ) (by simp [rule11, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule11, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨rule11.integrals[0]!, by simp [rule11], ?_⟩
  intro h
  simp [rule11, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

end

end OSR.Rubi.S1_1_3_7
