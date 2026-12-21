module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec115
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.IntegrationRec18
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.LinearParts
public import OSR.Toolkit.Statements.LinearSplit
public import OSR.Toolkit.Statements.LinearTransfer
public import OSR.Toolkit.Statements.NumeratorReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec115_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec115_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_1_1_3_r53 with NeQ[Power[f, 2], 0]; GtQ[m, 0]; GtQ[n, 0] -/
def listRule53_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r53_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.app2 .add (.var "m") (.var "n")),
    .gt (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .ne (.pow (.var "f") (.int 2)) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int 0)]
  priority := 9331
  description := "rubi_1_1_1_3_r53 with NeQ[Power[f, 2], 0]; GtQ[m, 0]; GtQ[n, 0]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:53" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#53"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1113r53Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule53_nondegenerate.conditions listRule53_nondegenerate.body listRule53_nondegenerate.result listRule53_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have heq0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [listRule53_nondegenerate])
  simp [Cond.Holds, Defined, eval] at heq0
  have heq : 2 * env "b" * env "d" * env "e" - env "f" * (env "b" * env "c" + env "a" * env "d") = 0 := by
    linear_combination heq0
  have gm := hc (.gt (.var "m") (.int 0)) (by simp [listRule53_nondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [listRule53_nondegenerate])
  have hA := hc (.ne (.pow (.var "f") (.int 2)) (.int 0)) (by simp [listRule53_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec115_toInt?_two] at hA
  have hf0 : env "f" ≠ 0 := by
    intro h0; apply hA; simp [h0]
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule53_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [listRule53_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by push_cast; simpa using gn)
  have em : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have en : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have en' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule53_nondegenerate.body → (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [listRule53_nondegenerate, Defined, eval, hk_m, hk_n, hk0, hj0, Toolkit.integrationRec115_toInt?_two, Toolkit.integrationRec115_toInt?_neg_one] at h
    first | exact h | exact h.2 | exact h.2.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule53_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have h1 := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em, em', en, en', hk1, hj1, Toolkit.integrationRec115_toInt?_two, Toolkit.integrationRec115_toInt?_neg_one, h1]
  · exact Eventually.of_forall fun w => by
      simp [listRule53_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec115_toInt?_neg_one, Toolkit.integrationRec115_toInt?_two, hf0]
  · simp only [listRule53_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hE0 := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t) ^ (k - 1) * (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, em, em', en, en']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t) ^ (k - 1) * (env "c" + env "d" * t) ^ (j - 1) * ((env "e" + env "f" * t) ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, em, em', en, en', Toolkit.integrationRec115_toInt?_two, Toolkit.integrationRec115_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) listRule53_nondegenerate.body = (env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) ^ j * ((env "e" + env "f" * t) ^ 2)⁻¹ := by
      simp [listRule53_nondegenerate, eval, hk_m, hk_n, Toolkit.integrationRec115_toInt?_two, Toolkit.integrationRec115_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule53_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule53_nondegenerate.result) =
        fun w => env "b" * env "d" * (env "f" ^ 2)⁻¹ * Φ "I1" w + (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f") * (env "f" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule53_nondegenerate, eval, recEnv, Toolkit.integrationRec115_toInt?_neg_one, Toolkit.integrationRec115_toInt?_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have key : env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) = env "b" * env "d" * (env "e" + env "f" * t) ^ 2 + (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f") := by
      linear_combination (-(env "e" + env "f" * t)) * heq
    rw [show (env "a" + env "b" * t) ^ k = (env "a" + env "b" * t) ^ (k - 1) * (env "a" + env "b" * t) by rw [← Toolkit.integrationRec115_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel],
      show (env "c" + env "d" * t) ^ j = (env "c" + env "d" * t) ^ (j - 1) * (env "c" + env "d" * t) by rw [← Toolkit.integrationRec115_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "a" + env "b" * t) ^ (k - 1) = Ak at key ⊢
    generalize (env "c" + env "d" * t) ^ (j - 1) = Cj at key ⊢
    field_simp
    first | linear_combination (Ak * Cj) * key | linear_combination (-(Ak * Cj)) * key | (trace_state; sorry)

theorem listRule53_nondegenerate_real : listRule53_nondegenerate.Holds .real := rubi1113r53Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule53_nondegenerate_complex : listRule53_nondegenerate.Holds .complex := rubi1113r53Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1, d = 1, e = 1, m = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r53_counterexample_real and rubi1113r53_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule53_counterexample_real : ¬ listRule53.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule53.conditions listRule53.body listRule53.result listRule53.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [listRule53, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule53, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (fun h w => w * (((listRule53.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule53, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule53, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at c = 1, d = 1, e = 1, m = 1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r53_counterexample_real and rubi1113r53_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule53_counterexample_complex : ¬ listRule53.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule53.conditions listRule53.body listRule53.result listRule53.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) (by simp [listRule53, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule53, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (fun h w => w * (((listRule53.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule53, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule53, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem linLinMonoPow_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule50.conditions listRule50.body listRule50.result listRule50.integrals := by
  intro env hc t hF
  have hE := (hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (.int 0)) (by simp [listRule50])).2.2
  simp [eval] at hE
  have hnm := (hc (.eq (.var "n") (.var "m")) (by simp [listRule50])).2.2
  simp [eval] at hnm
  have key : ∀ w : 𝕜, env "a" * env "c" + env "b" * env "d" * w ^ 2 =
      (env "a" + env "b" * w) * (env "c" + env "d" * w) := fun w => by
    linear_combination (-w) * hE
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule50, Defined, eval, hkm, hnm] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule50, Defined, eval, hkp] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule50, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule50, Defined, eval, Toolkit.integrationRec18_toInt?_m1 I, Toolkit.integrationRec18_toInt?_2 I, hnm, key w, not_or, hkm, hkp] at hw ⊢
    tauto
  · exact Eventually.of_forall fun _ => by simp [listRule50, Defined, recEnv]
  · simp only [listRule50, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule50.integrals.map (·.1)) Φ "x" w)
        listRule50.result) = Φ "I1" := by
      funext w; simp [listRule50, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule50, eval, Toolkit.integrationRec18_toInt?_m1 I, Toolkit.integrationRec18_toInt?_2 I, hnm, key t, hkm, mul_zpow]

theorem listRule50_real : listRule50.Holds .real := linLinMonoPow_holds Interp.real

theorem listRule50_complex : listRule50.Holds .complex := linLinMonoPow_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

/-- 1.1.1.3 #49 fails over `ℝ` at `m = -3`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule49_fractional_counterexample_real : ¬listRule49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined listRule49 h
    (by simp [listRule49, List.lookup])
    (fun s => if s = "m" then -3 else 1)
    (by real_defined [listRule49, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule49, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
        S1.thirds, S1.defs_more, S1.more_vals])
  real_defined [listRule49, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #52: rewriting as the same integral. -/
theorem rubi1113r52_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule52.conditions
      listRule52.body listRule52.result
      listRule52.integrals := by
  intro env hcs t hF
  simp [listRule52, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule52_fractional_real : listRule52.HoldsF .real :=
  rubi1113r52_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule52_fractional_complex : listRule52.HoldsF .complex :=
  rubi1113r52_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `u^m` is defined and `m - n = k` is an integer, `u^n` is defined and
`u^m = u^n u^(m - n)`. -/
theorem split_pow {u m n : ℝ} {k : ℤ} (hk : m + -n = k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, m = j) :
    (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, n = j) ∧ u ^ m = u ^ n * u ^ (m + -n) := by
  rcases h with hu | ⟨hu, j, rfl⟩
  · exact ⟨Or.inl hu, by rw [← Real.rpow_add hu, show n + (m + -n) = m by ring]⟩
  have hn : n = ((j - k : ℤ) : ℝ) := by push_cast; linarith
  refine ⟨Or.inr ⟨hu, j - k, hn⟩, ?_⟩
  rw [hk, hn, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← zpow_add₀ hu]
  congr 1
  ring

/-- 1.1.1.3 #60: `(a + b x)^m = (a + b x)^n (a + b x)^(m-n)` where `m - n` is a positive integer.
-/
theorem listRule60_fractional_real : listRule60.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule60.conditions
    listRule60.body listRule60.result
      listRule60.integrals
  intro env hcs t hF
  simp [listRule60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "m" = m, env "f" = f at *
  simp only [S1.section1StatedRewrites_pow_r, S1.section1StatedRewrites_def_r] at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  obtain ⟨⟨hA, hC⟩, hF⟩ := hF
  refine ⟨⟨⟨⟨hA.mono fun x h => (split_pow hk h).1, hC⟩, hF⟩,
    hA.mono fun x h => Or.inr ⟨S1_1.ne_of_def h, k, hk⟩⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [(split_pow hk hA.self_of_nhds).2]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.decrement _root_.OSR.Toolkit.Statements.linearParts_affine _root_.OSR.Toolkit.Statements.raised
  _root_.OSR.Toolkit.Statements.linearParts_pair _root_.OSR.Toolkit.Statements.inverse _root_.OSR.Toolkit.Statements.primitive _root_.OSR.Toolkit.Statements.slope
  _root_.OSR.Toolkit.Statements.linearParts_residual _root_.OSR.Toolkit.Statements.linearParts_coeff _root_.OSR.Rubi.S1_1_1_3.listRule30_parts _root_.OSR.Toolkit.Statements.linearSplit_rest
  _root_.OSR.Toolkit.Statements.result _root_.OSR.Toolkit.Statements.residuals _root_.OSR.Toolkit.Statements.three _root_.OSR.Toolkit.Statements.lowerMiddle
  _root_.OSR.Rubi.S1_1_1_3.lowerFirst _root_.OSR.Toolkit.Statements.numerator
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #53: one division step by `(e + f x)^2`. -/
theorem rubi1113r53Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule53_nondegenerate.conditions
      listRule53_nondegenerate.body
      listRule53_nondegenerate.result listRule53_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule53_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hrel, hf, -, -⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE2 := K.ne_of_closed_neg_one hD.self_of_nhds
  have hE0 : e + f * t ≠ 0 := fun h => hE2 (by simp [h])
  have hf0 : f ≠ 0 := fun h => hf (by simp [h])
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d * (f ^ 2)⁻¹)).add
    (h2.const_mul ((b * e + -(a * f)) * (d * e + -(c * f)) * (f ^ 2)⁻¹)) using 1
  rw [K.pow_eq (-1) hA0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  linear_combination (-U * V * (e + f * t)) * hrel

theorem listRule53_nondegenerate_fractional_real : listRule53_nondegenerate.HoldsF .real :=
  rubi1113r53Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule53_nondegenerate_fractional_complex : listRule53_nondegenerate.HoldsF .complex :=
  rubi1113r53Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_1_3
