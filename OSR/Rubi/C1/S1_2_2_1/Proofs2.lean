module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec12
public import OSR.Toolkit.IntegrationRec57
public import OSR.Toolkit.IntegrationRec6
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_1

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_2_2_1_r5 with NeQ[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_1_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 7))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9095
  description := "rubi_1_2_2_1_r5 with NeQ[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `(x Qᵖ)' + 2 p (2 a + b x²) Qᵖ⁻¹ = (4 p + 1) Qᵖ` for `Q = a + b x² + c x⁴`,
so `∫ Qᵖ` reduces to `∫ (2 a + b x²) Qᵖ⁻¹` for an integer `p ≥ 1`. -/
theorem quartPowReduce_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule4.conditions listRule4.body
      listRule4.result listRule4.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 0)) (by simp [listRule4])
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4, Defined, eval, hkp] at h
  have hp := Toolkit.integrationRec12_toInt?_val hkp
  have hppos : 0 < p := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨(p - 1).toNat, by omega⟩
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((k : 𝕜) + 1 + -1) = some k := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((k : 𝕜) + 1 - 1) = some k := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hk0 : ¬ ((k : ℤ) < 0) := by omega
  have h4 : (4 * ((k : 𝕜) + 1) + 1) ≠ 0 := by
    have : (4 * ((k : 𝕜) + 1) + 1) = ((4 * k + 5 : ℕ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show 4 * k + 5 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hp, e1, e2, e3, e4, Toolkit.integrationRec12_toInt?_2 I, Toolkit.toInt?_4 I, Toolkit.integrationRec12_toInt?_m1 I,
        I.toInt?_cast, hk0, hk1]
  · exact Eventually.of_forall fun w => by
      simp [listRule4, Defined, eval, recEnv, Toolkit.integrationRec12_toInt?_m1 I, Toolkit.integrationRec12_toInt?_2 I, Toolkit.toInt?_4 I, hp,
        e1, e2, e3, e4, I.toInt?_cast, hk0, hk1]
      exact h4
  · simp only [listRule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule4.integrals.map (·.1)) Φ "x" w)
        listRule4.result) = fun w =>
          w * (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ^ (k + 1) *
            (4 * ((k : 𝕜) + 1) + 1)⁻¹ +
          2 * ((k : 𝕜) + 1) * (4 * ((k : 𝕜) + 1) + 1)⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule4, eval, recEnv, Toolkit.integrationRec12_toInt?_m1 I, Toolkit.integrationRec12_toInt?_2 I, Toolkit.toInt?_4 I, hp, e1, e2, e3, e4,
        I.toInt?_cast, z1]
      try ring_nf
      try simp
    rw [hfun]
    have hQd : HasDerivAt (fun w : 𝕜 => env "a" + env "b" * w ^ 2 + env "c" * w ^ 4)
        (env "b" * (2 * t) + env "c" * (4 * t ^ 3)) t := by
      have := (((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a")).add
        ((hasDerivAt_pow 4 t).const_mul (env "c"))
      convert this using 1 <;> first | rfl | (simp; ring) | ring
    have hP := hQd.pow (k + 1)
    simp only [Nat.add_sub_cancel] at hP
    refine ((((hasDerivAt_id' t).mul hP).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [listRule4, eval, Toolkit.integrationRec12_toInt?_2 I, Toolkit.toInt?_4 I, hp, e1, e2, e3, e4, I.toInt?_cast, z1]
    have hI := mul_inv_cancel₀ h4
    linear_combination (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (k + 1) * hI

theorem listRule4_real : listRule4.Holds .real :=
  quartPowReduce_holds Interp.real Interp.real_lt_rat

theorem listRule4_complex : listRule4.Holds .complex :=
  quartPowReduce_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.1 #5** with `2 a (p + 1) (b² - 4 a c) ≠ 0`: the reduction of `(a + b x² + c x⁴)^p` for `p < -1`. -/
theorem rubi1221r5Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule30_nondegenerate.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rule30_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec57_toInt?_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule30_nondegenerate.body →
      (q < 0 → (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [rule30_nondegenerate, Defined, eval, hkp, Toolkit.integrationRec57_toInt?_two, Toolkit.integrationRec57_toInt?_four] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkp1, Toolkit.integrationRec57_toInt?_two, Toolkit.integrationRec57_toInt?_four]
    exact fun h' => h (by omega)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule30_nondegenerate, Defined, eval, recEnv, hkp1, Toolkit.integrationRec57_toInt?_two, Toolkit.integrationRec57_toInt?_four, Toolkit.integrationRec57_toInt?_neg_one]
    first | (refine ⟨⟨fun h' => h (by omega), ?_⟩, ?_⟩ <;> simpa using hW) | (refine ⟨fun h' => h (by omega), ?_⟩; simpa using hW) | (refine ⟨fun h' => h (by omega), ?_, ?_⟩ <;> simpa using hW)
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" ^ 2 + -1 * 2 * env "a" * env "c" + 2 * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") +
        env "b" * env "c" * (4 * env "p" + 7) * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkp1, Toolkit.integrationRec57_toInt?_two, Toolkit.integrationRec57_toInt?_four]
      try ring
    have hEF : eval I (Function.update env "x" t) rule30_nondegenerate.body = (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q := by
      simp [rule30_nondegenerate, eval, hkp, Toolkit.integrationRec57_toInt?_two, Toolkit.integrationRec57_toInt?_four]
    set u := (2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu_def
    have hU : 2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * u = 1 := by
      rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule30_nondegenerate.integrals.map (·.1)) Φ "x" w) rule30_nondegenerate.result) =
        fun w => (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c") * w - env "b" * env "c" * w ^ 3) * u *
          (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ^ (q + 1) + u * Φ "I1" w := by
      funext w
      simp [rule30_nondegenerate, eval, recEnv, hkp1, Toolkit.integrationRec57_toInt?_two, Toolkit.integrationRec57_toInt?_four, Toolkit.integrationRec57_toInt?_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) (2 * env "b" * t + 4 * env "c" * t ^ 3) t := by
      have := (((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 4 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; ring)
    have hN : HasDerivAt (fun w => -(env "b" ^ 2 + -1 * 2 * env "a" * env "c") * w - env "b" * env "c" * w ^ 3)
        (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c") - 3 * env "b" * env "c" * t ^ 2) t := by
      have := ((hasDerivAt_id' t).const_mul (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c"))).sub ((hasDerivAt_pow 3 t).const_mul (env "b" * env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; simp only [id])
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.integrationRec57_zpow_succ_of _ _ hA0]
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination Y * hU

theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real :=
  rubi1221r5Nondeg_holds Interp.real

theorem rule30_nondegenerate_complex : rule30_nondegenerate.Holds .complex :=
  rubi1221r5Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1221r5_counterexample_real and rubi1221r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule30_counterexample_real : ¬ rule30.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule30.conditions rule30.body rule30.result rule30.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "b" then 1 else 0) (1 : ℝ) (by simp [rule30, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec6_iv0, Toolkit.integrationRec6_iv1, Toolkit.integrationRec6_iv2, Toolkit.integrationRec6_iv3, Toolkit.integrationRec6_iv4, Toolkit.integrationRec6_ivm1, Toolkit.integrationRec6_ivm2, Toolkit.integrationRec6_ivm3, Toolkit.integrationRec6_ivm4, Toolkit.integrationRec6_ivm5, Toolkit.integrationRec6_ivm6, Toolkit.integrationRec6_ivm7, Toolkit.integrationRec6_ivm8, Toolkit.integrationRec6_ivm9, Toolkit.integrationRec6_ivm10, Toolkit.integrationRec6_ivm11, Toolkit.integrationRec6_ivm12, Toolkit.integrationRec6_ivnat, Toolkit.integrationRec6_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec6_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec6_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec6_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec6_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule30, Defined, eval, Interp.real, Toolkit.integrationRec6_iv0, Toolkit.integrationRec6_iv1, Toolkit.integrationRec6_iv2, Toolkit.integrationRec6_iv3, Toolkit.integrationRec6_iv4, Toolkit.integrationRec6_ivm1, Toolkit.integrationRec6_ivm2, Toolkit.integrationRec6_ivm3, Toolkit.integrationRec6_ivm4, Toolkit.integrationRec6_ivm5, Toolkit.integrationRec6_ivm6, Toolkit.integrationRec6_ivm7, Toolkit.integrationRec6_ivm8, Toolkit.integrationRec6_ivm9, Toolkit.integrationRec6_ivm10, Toolkit.integrationRec6_ivm11, Toolkit.integrationRec6_ivm12, Toolkit.integrationRec6_ivnat, Toolkit.integrationRec6_ivneg, hw] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec6_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec6_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec6_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec6_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule30.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "b" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule30, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule30, Defined, eval, Interp.real, Toolkit.integrationRec6_iv0, Toolkit.integrationRec6_iv1, Toolkit.integrationRec6_iv2, Toolkit.integrationRec6_iv3, Toolkit.integrationRec6_iv4, Toolkit.integrationRec6_ivm1, Toolkit.integrationRec6_ivm2, Toolkit.integrationRec6_ivm3, Toolkit.integrationRec6_ivm4, Toolkit.integrationRec6_ivm5, Toolkit.integrationRec6_ivm6, Toolkit.integrationRec6_ivm7, Toolkit.integrationRec6_ivm8, Toolkit.integrationRec6_ivm9, Toolkit.integrationRec6_ivm10, Toolkit.integrationRec6_ivm11, Toolkit.integrationRec6_ivm12, Toolkit.integrationRec6_ivnat, Toolkit.integrationRec6_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1221r5_counterexample_real and rubi1221r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule30_counterexample_complex : ¬ rule30.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule30.conditions rule30.body rule30.result rule30.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "b" then 1 else 0) (1 : ℂ) (by simp [rule30, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec6_iv0, Toolkit.integrationRec6_iv1, Toolkit.integrationRec6_iv2, Toolkit.integrationRec6_iv3, Toolkit.integrationRec6_iv4, Toolkit.integrationRec6_ivm1, Toolkit.integrationRec6_ivm2, Toolkit.integrationRec6_ivm3, Toolkit.integrationRec6_ivm4, Toolkit.integrationRec6_ivm5, Toolkit.integrationRec6_ivm6, Toolkit.integrationRec6_ivm7, Toolkit.integrationRec6_ivm8, Toolkit.integrationRec6_ivm9, Toolkit.integrationRec6_ivm10, Toolkit.integrationRec6_ivm11, Toolkit.integrationRec6_ivm12, Toolkit.integrationRec6_ivnat, Toolkit.integrationRec6_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec6_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec6_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec6_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec6_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule30, Defined, eval, Interp.complex, Toolkit.integrationRec6_iv0, Toolkit.integrationRec6_iv1, Toolkit.integrationRec6_iv2, Toolkit.integrationRec6_iv3, Toolkit.integrationRec6_iv4, Toolkit.integrationRec6_ivm1, Toolkit.integrationRec6_ivm2, Toolkit.integrationRec6_ivm3, Toolkit.integrationRec6_ivm4, Toolkit.integrationRec6_ivm5, Toolkit.integrationRec6_ivm6, Toolkit.integrationRec6_ivm7, Toolkit.integrationRec6_ivm8, Toolkit.integrationRec6_ivm9, Toolkit.integrationRec6_ivm10, Toolkit.integrationRec6_ivm11, Toolkit.integrationRec6_ivm12, Toolkit.integrationRec6_ivnat, Toolkit.integrationRec6_ivneg, hw] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec6_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec6_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec6_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec6_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule30.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "b" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule30, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule30, Defined, eval, Interp.complex, Toolkit.integrationRec6_iv0, Toolkit.integrationRec6_iv1, Toolkit.integrationRec6_iv2, Toolkit.integrationRec6_iv3, Toolkit.integrationRec6_iv4, Toolkit.integrationRec6_ivm1, Toolkit.integrationRec6_ivm2, Toolkit.integrationRec6_ivm3, Toolkit.integrationRec6_ivm4, Toolkit.integrationRec6_ivm5, Toolkit.integrationRec6_ivm6, Toolkit.integrationRec6_ivm7, Toolkit.integrationRec6_ivm8, Toolkit.integrationRec6_ivm9, Toolkit.integrationRec6_ivm10, Toolkit.integrationRec6_ivm11, Toolkit.integrationRec6_ivm12, Toolkit.integrationRec6_ivnat, Toolkit.integrationRec6_ivneg, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.1 #1 fails over `ℝ` at `b = 0` and `c = 0`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule1_fractional_counterexample_real : ¬listRule1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule1 h (by simp [listRule1, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [listRule1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule1, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule1] at hΦ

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

/-- 1.2.2.1 #6 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule31_fractional_counterexample_real : ¬rule31.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesG_rec_integral_defined rule31 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [rule31, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule31, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
  real_defined [rule31, substAtF, List.lookup, S1.section1StatedCounterexamplesG_root_one, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.1 #3: rewriting as the same integral. -/
theorem rubi1221r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions
      listRule3.body listRule3.result
      listRule3.integrals := by
  intro env hcs t hF
  simp [listRule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule3_fractional_real : listRule3.HoldsF .real :=
  rubi1221r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule3_fractional_complex : listRule3.HoldsF .complex :=
  rubi1221r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_2_1.rule30 _root_.OSR.Rubi.S1_2_2_1.rule3 _root_.OSR.Rubi.S1_2_2_1.rule10
  _root_.OSR.Rubi.S1_2_2_1.rule11
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #5: raising a negative half-integer exponent of `a + b x^2 + c x^4`. -/
theorem rubi1221r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
      rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hD, -, -, ⟨ha, hp⟩, -⟩ := hcs
  have hQ0 := K.ne_zero _ _ hF.self_of_nhds
  have hQ := hF.mono fun x h => K.defined_add_one h
  refine ⟨hQ, fun Φ h1 => ⟨⟨hQ, Or.inl ⟨⟨ha, hp⟩, hD⟩⟩, ?_⟩⟩
  have d1 := K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hQ.self_of_nhds
    ((((hasDerivAt_pow 2 t).const_mul b).const_add a).add ((hasDerivAt_pow 4 t).const_mul c))
  have d2 : HasDerivAt (fun v => v * (b ^ 2 + -(2 * a * c) + b * c * v ^ 2))
      (b ^ 2 + -(2 * a * c) + 3 * b * c * t ^ 2) t :=
    ((hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).const_mul (b * c)).const_add _)).congr_deriv
      (by push_cast; ring)
  have ha0 := ha
  refine (((d2.mul d1).mul_const _).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [K.pow_add_one p hQ0]
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = U
  generalize hs : b ^ 2 + -(4 * a * c) = s at *
  generalize hz : a + b * t ^ 2 + c * t ^ 4 = z at *
  field_simp
  push_cast
  subst hs hz
  ring

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
  rubi1221r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
  rubi1221r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_2_1
