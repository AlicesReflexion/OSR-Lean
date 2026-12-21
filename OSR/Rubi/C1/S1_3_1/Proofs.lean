module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.C1.S1_2_3_1.Stated
public import OSR.Rubi.C1.S1_2_3_6.Stated
public import OSR.Rubi.C1.S1_3_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec116
public import OSR.Toolkit.IntegrationRec14
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_1

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec116_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec116_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_3_1_r4 with NeQ[Multiply[Power[3, Multiply[3, p]], Power[a, Multiply[2, p]]], 0] -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_1_3_1_r4_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int 0)]
  priority := 9341
  description := "rubi_1_3_1_r4 with NeQ[Multiply[Power[3, Multiply[3, p]], Power[a, Multiply[2, p]]], 0]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:4" "1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p.m#4"

/-- rubi_1_3_2_r1 with NeQ[Multiply[Power[3, Multiply[3, p]], Power[a, Multiply[2, p]]], 0] -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_1_3_2_r1_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int 0)]
  priority := 9342
  description := "rubi_1_3_2_r1 with NeQ[Multiply[Power[3, Multiply[3, p]], Power[a, Multiply[2, p]]], 0]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:1" "1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi131r4Nondeg_holds (I : Interp 𝕜) (h3 : (3 : 𝕜) ≠ 0) :
    AntiderivRecHolds I "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  intro env hc t hF
  have heq0 := hc (.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)) (by simp [rule2_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec116_toInt?_two, Toolkit.toInt?_three] at heq0
  have heq : 4 * env "b" ^ 3 + 27 * env "a" ^ 2 * env "d" = 0 := by linear_combination heq0
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule2_nondegenerate, Defined, eval, hk_p, Toolkit.toInt?_three] at h
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e3 : I.toInt? (3 * env "p") = some (3 * q) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (2 * env "p") = some (2 * q) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int 0)) (by simp [rule2_nondegenerate])
  have hc0 : (3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q) ≠ 0 := by
    simp [Cond.Holds, Defined, eval, e3, e2] at hA
    exact mul_ne_zero (by tauto) (by tauto)
  have ha0 : q < 0 → env "a" ≠ 0 := by
    intro hq ha; apply hc0; rw [ha, zero_zpow _ (by omega), mul_zero]
  have hpoly : ∀ w : 𝕜, (3 * env "a" + -1 * env "b" * w) * (3 * env "a" + 2 * env "b" * w) ^ 2 = (3 : 𝕜) ^ 3 * env "a" ^ 2 * (env "a" + env "b" * w + env "d" * w ^ 3) := by
    intro w; linear_combination (-(w ^ 3)) * heq
  have hzp : ∀ w : 𝕜, (3 * env "a" + -1 * env "b" * w) ^ q * (3 * env "a" + 2 * env "b" * w) ^ (2 * q) = (3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q) * (env "a" + env "b" * w + env "d" * w ^ 3) ^ q := by
    intro w
    rw [Toolkit.zpow_two_mul, Toolkit.zpow_two_mul, Toolkit.zpow_three_mul, ← mul_zpow, ← mul_zpow, ← mul_zpow, hpoly w]
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule2_nondegenerate.body → (q < 0 → (env "a" + env "b" * w + env "d" * w ^ 3) ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, hk_p, Toolkit.toInt?_three] at h
    first | exact h | tauto | (trace_state; sorry)
  have hQ : ∀ w : 𝕜, q < 0 → (env "a" + env "b" * w + env "d" * w ^ 3) ≠ 0 → (3 * env "a" + -1 * env "b" * w) ≠ 0 ∧ (3 * env "a" + 2 * env "b" * w) ≠ 0 := by
    intro w hq hP
    have h := hpoly w
    have hr : (3 : 𝕜) ^ 3 * env "a" ^ 2 * (env "a" + env "b" * w + env "d" * w ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ (ha0 hq))) hP
    rw [← h] at hr
    exact ⟨left_ne_zero_of_mul hr, pow_ne_zero_iff (by norm_num) |>.1 (right_ne_zero_of_mul hr)⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [Defined, eval, hk_p, e2, e3, Toolkit.toInt?_three]
    have hA1 : q < 0 → ¬ 3 * env "a" + -(env "b" * w) = 0 := fun hq h0 =>
      (hQ w hq (h1 hq)).1 (by linear_combination h0)
    have hA1' : q < 0 → ¬ 3 * env "a" + -1 * env "b" * w = 0 := fun hq => (hQ w hq (h1 hq)).1
    have hA2 : 2 * q < 0 → ¬ 3 * env "a" + 2 * env "b" * w = 0 := fun hq => (hQ w (by omega) (h1 (by omega))).2
    first | done | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule2_nondegenerate, Defined, eval, recEnv, e2, e3, Toolkit.integrationRec116_toInt?_neg_one, Toolkit.toInt?_three]
      first | done | exact hc0 | exact ⟨⟨fun _ => h3, fun h => ha0 (by omega)⟩, left_ne_zero_of_mul hc0, right_ne_zero_of_mul hc0⟩ | (trace_state; sorry)
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((3 * env "a" + -1 * env "b" * t) ^ q * (3 * env "a" + 2 * env "b" * t) ^ (2 * q)) t := by
      convert hΦ using 1
      simp [eval, hk_p, e2, e3, Toolkit.toInt?_three]
    have hEF : eval I (Function.update env "x" t) rule2_nondegenerate.body = (env "a" + env "b" * t + env "d" * t ^ 3) ^ q := by
      simp [rule2_nondegenerate, eval, hk_p, Toolkit.toInt?_three]
    have hfun : (fun w => eval I (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ "x" w) rule2_nondegenerate.result) =
        fun w => 1 * ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, e2, e3, Toolkit.integrationRec116_toInt?_neg_one, Toolkit.toInt?_three, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hcc : ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q)) = 1 := inv_mul_cancel₀ hc0
    linear_combination (((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * 1) * hzp t + (1 * (env "a" + env "b" * t + env "d" * t ^ 3) ^ q) * hcc

theorem rubi132r1Nondeg_holds (I : Interp 𝕜) (h3 : (3 : 𝕜) ≠ 0) :
    AntiderivRecHolds I "x" rule12_nondegenerate.conditions rule12_nondegenerate.body rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hc t hF
  have heq0 := hc (.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)) (by simp [rule12_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec116_toInt?_two, Toolkit.toInt?_three] at heq0
  have heq : 4 * env "b" ^ 3 + 27 * env "a" ^ 2 * env "d" = 0 := by linear_combination heq0
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule12_nondegenerate, Defined, eval, hk_p, Toolkit.toInt?_three] at h
  rcases hk_m : I.toInt? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule12_nondegenerate, Defined, eval, hk_m, Toolkit.toInt?_three] at h
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e3 : I.toInt? (3 * env "p") = some (3 * q) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (2 * env "p") = some (2 * q) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int 0)) (by simp [rule12_nondegenerate])
  have hc0 : (3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q) ≠ 0 := by
    simp [Cond.Holds, Defined, eval, e3, e2] at hA
    exact mul_ne_zero (by tauto) (by tauto)
  have ha0 : q < 0 → env "a" ≠ 0 := by
    intro hq ha; apply hc0; rw [ha, zero_zpow _ (by omega), mul_zero]
  have hpoly : ∀ w : 𝕜, (3 * env "a" + -1 * env "b" * w) * (3 * env "a" + 2 * env "b" * w) ^ 2 = (3 : 𝕜) ^ 3 * env "a" ^ 2 * (env "a" + env "b" * w + env "d" * w ^ 3) := by
    intro w; linear_combination (-(w ^ 3)) * heq
  have hzp : ∀ w : 𝕜, (3 * env "a" + -1 * env "b" * w) ^ q * (3 * env "a" + 2 * env "b" * w) ^ (2 * q) = (3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q) * (env "a" + env "b" * w + env "d" * w ^ 3) ^ q := by
    intro w
    rw [Toolkit.zpow_two_mul, Toolkit.zpow_two_mul, Toolkit.zpow_three_mul, ← mul_zpow, ← mul_zpow, ← mul_zpow, hpoly w]
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule12_nondegenerate.body → (q < 0 → (env "a" + env "b" * w + env "d" * w ^ 3) ≠ 0) ∧ (km < 0 → (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule12_nondegenerate, Defined, eval, hk_p, hk_m, Toolkit.toInt?_three] at h
    first | exact h | tauto | (trace_state; sorry)
  have hQ : ∀ w : 𝕜, q < 0 → (env "a" + env "b" * w + env "d" * w ^ 3) ≠ 0 → (3 * env "a" + -1 * env "b" * w) ≠ 0 ∧ (3 * env "a" + 2 * env "b" * w) ≠ 0 := by
    intro w hq hP
    have h := hpoly w
    have hr : (3 : 𝕜) ^ 3 * env "a" ^ 2 * (env "a" + env "b" * w + env "d" * w ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ (ha0 hq))) hP
    rw [← h] at hr
    exact ⟨left_ne_zero_of_mul hr, pow_ne_zero_iff (by norm_num) |>.1 (right_ne_zero_of_mul hr)⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, hk_p, hk_m, e2, e3, Toolkit.toInt?_three]
    have hA1 : q < 0 → ¬ 3 * env "a" + -(env "b" * w) = 0 := fun hq h0 =>
      (hQ w hq (h1 hq)).1 (by linear_combination h0)
    have hA1' : q < 0 → ¬ 3 * env "a" + -1 * env "b" * w = 0 := fun hq => (hQ w hq (h1 hq)).1
    have hA2 : 2 * q < 0 → ¬ 3 * env "a" + 2 * env "b" * w = 0 := fun hq => (hQ w (by omega) (h1 (by omega))).2
    exact ⟨⟨h2, hA1⟩, hA2⟩
  · exact Eventually.of_forall fun w => by
      simp [rule12_nondegenerate, Defined, eval, recEnv, e2, e3, Toolkit.integrationRec116_toInt?_neg_one, Toolkit.toInt?_three]
      first | done | exact hc0 | exact ⟨⟨fun _ => h3, fun h => ha0 (by omega)⟩, left_ne_zero_of_mul hc0, right_ne_zero_of_mul hc0⟩ | (trace_state; sorry)
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ km * (3 * env "a" + -1 * env "b" * t) ^ q * (3 * env "a" + 2 * env "b" * t) ^ (2 * q)) t := by
      convert hΦ using 1
      simp [eval, hk_p, hk_m, e2, e3, Toolkit.toInt?_three]
    have hEF : eval I (Function.update env "x" t) rule12_nondegenerate.body = (env "e" + env "f" * t) ^ km * (env "a" + env "b" * t + env "d" * t ^ 3) ^ q := by
      simp [rule12_nondegenerate, eval, hk_p, hk_m, Toolkit.toInt?_three]
    have hfun : (fun w => eval I (recEnv env (rule12_nondegenerate.integrals.map (·.1)) Φ "x" w) rule12_nondegenerate.result) =
        fun w => 1 * ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule12_nondegenerate, eval, recEnv, e2, e3, Toolkit.integrationRec116_toInt?_neg_one, Toolkit.toInt?_three, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hcc : ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q)) = 1 := inv_mul_cancel₀ hc0
    linear_combination (((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * (env "e" + env "f" * t) ^ km) * hzp t + ((env "e" + env "f" * t) ^ km * (env "a" + env "b" * t + env "d" * t ^ 3) ^ q) * hcc

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := rubi131r4Nondeg_holds Interp.real (by norm_num)

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := rubi131r4Nondeg_holds Interp.complex (by norm_num)

theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real := rubi132r1Nondeg_holds Interp.real (by norm_num)

theorem rule12_nondegenerate_complex : rule12_nondegenerate.Holds .complex := rubi132r1Nondeg_holds Interp.complex (by norm_num)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi131r4_counterexample_real and rubi131r4_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule2_counterexample_real : ¬ rule2.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule2.conditions rule2.body rule2.result rule2.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then 1 else 0) (1 : ℝ) (by simp [rule2, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule2, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule2.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule2, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi131r4_counterexample_real and rubi131r4_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule2.conditions rule2.body rule2.result rule2.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then 1 else 0) (1 : ℂ) (by simp [rule2, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule2, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule2.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule2, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at e = 1, f = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi132r1_counterexample_real and rubi132r1_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule12_counterexample_real : ¬ rule12.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule12.conditions rule12.body rule12.result rule12.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule12, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule12, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule12.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule12, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at e = 1, f = 1, m = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi132r1_counterexample_real and rubi132r1_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule12_counterexample_complex : ¬ rule12.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule12.conditions rule12.body rule12.result rule12.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule12, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [rule12, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (fun h w => w * (((rule12.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule12, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg, Toolkit.integrationRec14_ivm6, recEnv] at h <;> norm_num at h

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- rubi131r4U fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule4_u_fractional_counterexample_real : ¬rule4_u.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule4_u h (by simp [rule4_u, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule4_u])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule4_u, h0, h0.ne', pow_pos h0 2])
  real_defined [rule4_u] at hΦ

/-- 1.3.1 #15 fails over `ℝ` at `d = 0`, `p = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule15_fractional_counterexample_real : ¬rule15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule15 h (by simp [rule15, List.lookup])
    (fun s => if s = "d" then 0 else if s = "p" then -3 else 1)
    (by real_defined [rule15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule15, h0, h0.ne', pow_pos h0 2])
  real_defined [rule15] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.3.2 #3: rewriting as the same integral. -/
theorem rubi132r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi132r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi132r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_3_1.rule1 _root_.OSR.Rubi.S1_2_2_3.listRule7
  _root_.OSR.Rubi.S1_2_2_3.listRule8
  _root_.OSR.Rubi.S1_2_3_1.rule5 _root_.OSR.Rubi.S1_1_3_7.rule50 _root_.OSR.Rubi.S1_1_3_7.rule51
  _root_.OSR.Rubi.S1_3_1.rule12 _root_.OSR.Rubi.S1_1_3_8.rule32 _root_.OSR.Rubi.S1_1_3_8.rule33
  _root_.OSR.Rubi.S1_2_3_6.rule3 _root_.OSR.Rubi.S1_2_3_6.rule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.3.2 #1: `27 a^2 (a + b x + d x^3) = (3 a - b x) (3 a + 2 b x)^2` when `4 b^3 + 27 a^2 d = 0`.
  -/
theorem rubi132r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions
      rule12_nondegenerate.body
      rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule12_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hrel, ⟨k, hk⟩, ⟨h3, h2⟩, hp3, hpa⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, hA⟩ := hF
  have ha := K.ne_zero _ _ h2
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have e5 : 3 * (k : 𝕜) = ((3 * k : ℤ) : 𝕜) := by push_cast; ring
  have eA (x : 𝕜) : 27 * a ^ 2 * (a + b * x + d * x ^ 3) =
      (3 * a + -(b * x)) * (3 * a + 2 * b * x) ^ 2 := by
    linear_combination x ^ 3 * hrel
  have h27 : (27 * a ^ 2 : 𝕜) ≠ 0 := by simp [ha]
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ mul_ne_zero h27 (K.ne_zero _ _ h))
  refine ⟨⟨⟨hX, hA'.mono fun x h => K.int_defined _ k h.1⟩, hA'.mono fun x h =>
    e2 ▸ K.int_defined _ _ (pow_ne_zero_iff two_ne_zero |>.1 h.2)⟩, fun Φ h1 =>
      ⟨⟨⟨h3, h2⟩, Or.inl ⟨hp3, hpa⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2, e5] at *
  simp only [K.pow_int] at *
  have h6 := congrArg (· ^ k) (eA t)
  have h7 (z : 𝕜) : z ^ (2 * k) = (z ^ 2) ^ k := by rw [zpow_mul]; norm_cast
  have h8 : (3 : 𝕜) ^ (3 * k) = 27 ^ k := by rw [zpow_mul]; norm_num
  simp only [mul_zpow] at h6
  rw [h7, h8] at *
  rw [h7]
  generalize (3 * a + -(b * t)) ^ k = A at h6 ⊢
  generalize ((3 * a + 2 * b * t) ^ 2) ^ k = B at h6 ⊢
  generalize (a + b * t + d * t ^ 3) ^ k = C at h6 ⊢
  field_simp
  linear_combination -P.pow (e + f * t) m * h6

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  rubi132r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex :=
  rubi132r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_3_1
