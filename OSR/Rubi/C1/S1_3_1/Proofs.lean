module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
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
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MiscellaneousAlgebraic
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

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
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_three] at heq0
  have heq : 4 * env "b" ^ 3 + 27 * env "a" ^ 2 * env "d" = 0 := by linear_combination heq0
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule2_nondegenerate, Defined, eval, hk_p, Toolkit.toInt_three] at h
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
    simp [rule2_nondegenerate, Defined, eval, hk_p, Toolkit.toInt_three] at h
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
    simp [Defined, eval, hk_p, e2, e3, Toolkit.toInt_three]
    have hA1 : q < 0 → ¬ 3 * env "a" + -(env "b" * w) = 0 := fun hq h0 =>
      (hQ w hq (h1 hq)).1 (by linear_combination h0)
    have hA1' : q < 0 → ¬ 3 * env "a" + -1 * env "b" * w = 0 := fun hq => (hQ w hq (h1 hq)).1
    have hA2 : 2 * q < 0 → ¬ 3 * env "a" + 2 * env "b" * w = 0 := fun hq => (hQ w (by omega) (h1 (by omega))).2
    first | done | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule2_nondegenerate, Defined, eval, recEnv, e2, e3, Toolkit.toInt_neg_one, Toolkit.toInt_three]
      first | done | exact hc0 | exact ⟨⟨fun _ => h3, fun h => ha0 (by omega)⟩, left_ne_zero_of_mul hc0, right_ne_zero_of_mul hc0⟩ | (trace_state; sorry)
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((3 * env "a" + -1 * env "b" * t) ^ q * (3 * env "a" + 2 * env "b" * t) ^ (2 * q)) t := by
      convert hΦ using 1
      simp [eval, hk_p, e2, e3, Toolkit.toInt_three]
    have hEF : eval I (Function.update env "x" t) rule2_nondegenerate.body = (env "a" + env "b" * t + env "d" * t ^ 3) ^ q := by
      simp [rule2_nondegenerate, eval, hk_p, Toolkit.toInt_three]
    have hfun : (fun w => eval I (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ "x" w) rule2_nondegenerate.result) =
        fun w => 1 * ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, e2, e3, Toolkit.toInt_neg_one, Toolkit.toInt_three, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hcc : ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q)) = 1 := inv_mul_cancel₀ hc0
    linear_combination (((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * 1) * hzp t + (1 * (env "a" + env "b" * t + env "d" * t ^ 3) ^ q) * hcc

theorem rubi132r1Nondeg_holds (I : Interp 𝕜) (h3 : (3 : 𝕜) ≠ 0) :
    AntiderivRecHolds I "x" rule12_nondegenerate.conditions rule12_nondegenerate.body rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hc t hF
  have heq0 := hc (.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)) (by simp [rule12_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_three] at heq0
  have heq : 4 * env "b" ^ 3 + 27 * env "a" ^ 2 * env "d" = 0 := by linear_combination heq0
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule12_nondegenerate, Defined, eval, hk_p, Toolkit.toInt_three] at h
  rcases hk_m : I.toInt? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule12_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_three] at h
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
    simp [rule12_nondegenerate, Defined, eval, hk_p, hk_m, Toolkit.toInt_three] at h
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
    simp [Defined, eval, hk_p, hk_m, e2, e3, Toolkit.toInt_three]
    have hA1 : q < 0 → ¬ 3 * env "a" + -(env "b" * w) = 0 := fun hq h0 =>
      (hQ w hq (h1 hq)).1 (by linear_combination h0)
    have hA1' : q < 0 → ¬ 3 * env "a" + -1 * env "b" * w = 0 := fun hq => (hQ w hq (h1 hq)).1
    have hA2 : 2 * q < 0 → ¬ 3 * env "a" + 2 * env "b" * w = 0 := fun hq => (hQ w (by omega) (h1 (by omega))).2
    exact ⟨⟨h2, hA1⟩, hA2⟩
  · exact Eventually.of_forall fun w => by
      simp [rule12_nondegenerate, Defined, eval, recEnv, e2, e3, Toolkit.toInt_neg_one, Toolkit.toInt_three]
      first | done | exact hc0 | exact ⟨⟨fun _ => h3, fun h => ha0 (by omega)⟩, left_ne_zero_of_mul hc0, right_ne_zero_of_mul hc0⟩ | (trace_state; sorry)
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ km * (3 * env "a" + -1 * env "b" * t) ^ q * (3 * env "a" + 2 * env "b" * t) ^ (2 * q)) t := by
      convert hΦ using 1
      simp [eval, hk_p, hk_m, e2, e3, Toolkit.toInt_three]
    have hEF : eval I (Function.update env "x" t) rule12_nondegenerate.body = (env "e" + env "f" * t) ^ km * (env "a" + env "b" * t + env "d" * t ^ 3) ^ q := by
      simp [rule12_nondegenerate, eval, hk_p, hk_m, Toolkit.toInt_three]
    have hfun : (fun w => eval I (recEnv env (rule12_nondegenerate.integrals.map (·.1)) Φ "x" w) rule12_nondegenerate.result) =
        fun w => 1 * ((3 : 𝕜) ^ (3 * q) * env "a" ^ (2 * q))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule12_nondegenerate, eval, recEnv, e2, e3, Toolkit.toInt_neg_one, Toolkit.toInt_three, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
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

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_3_1.rule12_complex : OSR.Rubi.S1_3_1.rule12.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_3_1.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int 0))]
    (by simp [OSR.Rubi.S1_3_1.rule12, OSR.Rubi.S1_3_1.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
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
    OSR.Rubi.S1_3_1.rule12_nondegenerate_complex

theorem OSR.Rubi.S1_3_1.rule12_fractional_complex : OSR.Rubi.S1_3_1.rule12.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_3_1.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int 0))]
    (by simp [OSR.Rubi.S1_3_1.rule12, OSR.Rubi.S1_3_1.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h1
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.complex] at h0 h2 h3 ⊢ <;>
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
    OSR.Rubi.S1_3_1.rule12_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_3_1.rule12_fractional_real : OSR.Rubi.S1_3_1.rule12.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_3_1.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int 0))]
    (by simp [OSR.Rubi.S1_3_1.rule12, OSR.Rubi.S1_3_1.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h1
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, OSR.Interp.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_3_1.rule12_nondegenerate_fractional_real

theorem OSR.Rubi.S1_3_1.rule12_real : OSR.Rubi.S1_3_1.rule12.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_3_1.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int 0))]
    (by simp [OSR.Rubi.S1_3_1.rule12, OSR.Rubi.S1_3_1.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_3_1.rule12])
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
    OSR.Rubi.S1_3_1.rule12_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_3_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.3.1 #4, with 4 b^3 d + 27 a^2 d^2 ≥ 0, -9 a d^2 + √(3) d √(4 b^3 d + 27 a^2 d^2) > 0. -/
def rule4_u_nondegenerate : CRule where
  id := "integration.rubi_1_3_1_u_r4_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 3) (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "d", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.int 0)]
  priority := 203060
  description := "RUBI 1.3.1 #4"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:4" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#4"

theorem rule4_u_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule4_u_nondegenerate.conditions rule4_u_nondegenerate.body rule4_u_nondegenerate.result rule4_u_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4_u_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, hb, hd, -, hr, ⟨hs, hR⟩, hW⟩ := hc
  have hs2 := L.root_sq _ hs
  have hR2 := L.root_sq _ hR
  have dW := L.pow_of_pos (p := 3⁻¹) hW
  have hq := L.pow_root dW 3 (by norm_num)
  have q0 := L.pow_ne dW
  have d2 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 2)
  have d3 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 3)
  have d9 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 9)
  have d6 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 6)
  have d18 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 18)
  have d12 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 12)
  have hα := L.pow_root d2 3 (by norm_num)
  have hβ := L.pow_root d3 3 (by norm_num)
  have a0 := L.pow_ne d2
  have b0 := L.pow_ne d3
  have e9 := (L.scale 3 3 (1 * 3⁻¹) (.inr (L.lt_ofNat 3))
    (by rw [show (3 : 𝕜) * 3 = 9 by norm_num]; exact d9)).2.2
  have e6 := (L.scale 2 3 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 3 = 6 by norm_num]; exact d6)).2.2
  have e18 := (L.scale 2 9 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 9 = 18 by norm_num]; exact d18)).2.2
  have e12 := (L.scale 2 6 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 6 = 12 by norm_num]; exact d12)).2.2
  rw [show (3 : 𝕜) * 3 = 9 by norm_num] at e9
  rw [show (2 : 𝕜) * 3 = 6 by norm_num] at e6
  rw [show (2 : 𝕜) * 9 = 18 by norm_num, e9] at e18
  rw [show (2 : 𝕜) * 6 = 12 by norm_num, e6] at e12
  have h30 : (3 : 𝕜) ≠ 0 := by norm_num
  have n1 := mul_ne_zero h30 q0
  have n2 := L.pow_ne d18
  have n3 := mul_ne_zero h30 (pow_ne_zero 2 q0)
  have n4 := mul_ne_zero h30 (L.pow_ne d12)
  have n5 := mul_ne_zero b0 q0
  simp only [hs, hR, dW, d2, d3, d18, d12, n1, n2, n3, n4, n5, or_true, true_and, and_true,
    not_false_eq_true]
  rw [e18, e12]
  generalize P.pow 2 (1 * 3⁻¹) = α at *
  generalize P.pow 3 (1 * 3⁻¹) = β at *
  have hW2 : (-9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) ^ 2 +
      18 * a * d ^ 2 * (-9 * a * d ^ 2 + I.root 3 2 * d *
        I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) = 12 * b ^ 3 * d ^ 3 := by
    linear_combination d ^ 2 * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2 ^ 2 * hs2 +
      3 * d ^ 2 * hR2
  generalize -9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2
      * d ^ 2) 2 = W at *
  generalize P.pow W 3⁻¹ = q at *
  obtain ⟨S, hS⟩ : ∃ S, S = α * (β * β) * b * d * (3 * q)⁻¹ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = q * (α * (β * β))⁻¹ := ⟨_, rfl⟩
  have e1 : S * T = b * d * 3⁻¹ := by rw [hS, hT]; field_simp
  have e2 : S ^ 3 = 2 * b ^ 3 * d ^ 3 * (3 * W)⁻¹ := by
    rw [show S ^ 3 = α ^ 3 * β ^ 3 * β ^ 3 * b ^ 3 * d ^ 3 * (27 * q ^ 3)⁻¹ by
      rw [hS]; field_simp; ring, hα, hβ, hq]
    field_simp
    ring
  have e3 : T ^ 3 = W * 18⁻¹ := by
    rw [show T ^ 3 = q ^ 3 * (α ^ 3 * β ^ 3 * β ^ 3)⁻¹ by rw [hT]; field_simp, hα, hβ, hq]
    norm_num
  have W0 : W ≠ 0 := hq ▸ pow_ne_zero 3 q0
  have e4 : S ^ 3 - T ^ 3 = a * d ^ 2 := by
    rw [e2, e3]
    field_simp
    linear_combination -3 * hW2
  have e5 : α * (α * β) * b ^ 2 * d ^ 2 * (3 * q ^ 2)⁻¹ = S ^ 2 := by
    rw [hS]
    field_simp
    linear_combination -hβ
  have e6 : q ^ 2 * (3 * (α * (α * β)))⁻¹ = T ^ 2 := by
    rw [hT]
    field_simp
    linear_combination hβ
  have e7 : α * b * d * (β * q)⁻¹ = S := by
    rw [hS]
    field_simp
    linear_combination -hβ
  have e8 : (S + -T + d * x) * (b * d * 3⁻¹ + S ^ 2 + T ^ 2 + -1 * d * (S + -T) * x +
      d ^ 2 * x ^ 2) = d ^ 2 * (a + b * x + d * x ^ 3) := by
    linear_combination e4 + (2 * d * x - (S - T)) * e1
  have e9 : -1 * q * (α * (β * β))⁻¹ = -T := by rw [hT]; ring
  have h1 := L.pow.ne_zero _ _ hF
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 (e8 ▸ mul_ne_zero (pow_ne_zero 2 hd) h1)
  rw [← hS, e9, e5, e6, e7]
  have p1 := L.int_pow (e := (k : 𝕜)) k h2 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h1 rfl rfl
  have p4 := L.int_pow (v := d) (e := 2 * (k : 𝕜)) (2 * k) hd (by push_cast; ring) rfl
  have h4 := zpow_ne_zero (2 * k) hd
  have h5 := congrArg (· ^ k) e8
  simp only [mul_zpow] at h5
  have e10 : (d ^ 2) ^ k = d ^ (2 * k) := by rw [zpow_mul, zpow_ofNat]
  rw [e10] at h5
  rw [p1.2, p2.2, p3.2, p4.2]
  refine ⟨⟨p1.1, p2.1⟩, ⟨p4.1, h4⟩, ?_⟩
  generalize (S + -T + d * x) ^ k = A at *
  generalize (b * d * 3⁻¹ + S ^ 2 + T ^ 2 + -1 * d * (S + -T) * x + d ^ 2 * x ^ 2) ^ k = B at *
  generalize d ^ (2 * k) = D at *
  rw [one_mul, inv_mul_eq_div, div_eq_iff h4]
  linear_combination h5


theorem rule4_u_nondegenerate_fractional_real : rule4_u_nondegenerate.HoldsF .real := rule4_u_nondegenerate_linear NearLaws.real

theorem rule4_u_nondegenerate_fractional_complex : rule4_u_nondegenerate.HoldsF .complex := rule4_u_nondegenerate_linear NearLaws.complex

/-- RUBI 1.3.1 #15, with 4 b^3 d + 27 a^2 d^2 ≥ 0, -9 a d^2 + √(3) d √(4 b^3 d + 27 a^2 d^2) > 0. -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_1_3_1_r15_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 3) (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "d", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.int 0)]
  priority := 203071
  description := "RUBI 1.3.1 #15"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:15" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#15"

theorem rule15_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions rule15_nondegenerate.body rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule15_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "d" = d,
      env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, -, -, hb, hd, hr, ⟨hs, hR⟩, hW⟩ := hc
  obtain ⟨h0, hF⟩ := hF
  have hs2 := L.root_sq _ hs
  have hR2 := L.root_sq _ hR
  have dW := L.pow_of_pos (p := 3⁻¹) hW
  have hq := L.pow_root dW 3 (by norm_num)
  have q0 := L.pow_ne dW
  have d2 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 2)
  have d3 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 3)
  have d9 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 9)
  have d6 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 6)
  have d18 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 18)
  have d12 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 12)
  have hα := L.pow_root d2 3 (by norm_num)
  have hβ := L.pow_root d3 3 (by norm_num)
  have a0 := L.pow_ne d2
  have b0 := L.pow_ne d3
  have e9 := (L.scale 3 3 (1 * 3⁻¹) (.inr (L.lt_ofNat 3))
    (by rw [show (3 : 𝕜) * 3 = 9 by norm_num]; exact d9)).2.2
  have e6 := (L.scale 2 3 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 3 = 6 by norm_num]; exact d6)).2.2
  have e18 := (L.scale 2 9 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 9 = 18 by norm_num]; exact d18)).2.2
  have e12 := (L.scale 2 6 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 6 = 12 by norm_num]; exact d12)).2.2
  rw [show (3 : 𝕜) * 3 = 9 by norm_num] at e9
  rw [show (2 : 𝕜) * 3 = 6 by norm_num] at e6
  rw [show (2 : 𝕜) * 9 = 18 by norm_num, e9] at e18
  rw [show (2 : 𝕜) * 6 = 12 by norm_num, e6] at e12
  have h30 : (3 : 𝕜) ≠ 0 := by norm_num
  have n1 := mul_ne_zero h30 q0
  have n2 := L.pow_ne d18
  have n3 := mul_ne_zero h30 (pow_ne_zero 2 q0)
  have n4 := mul_ne_zero h30 (L.pow_ne d12)
  have n5 := mul_ne_zero b0 q0
  simp only [hs, hR, dW, d2, d3, d18, d12, n1, n2, n3, n4, n5, or_true, true_and, and_true,
    not_false_eq_true]
  rw [e18, e12]
  generalize P.pow 2 (1 * 3⁻¹) = α at *
  generalize P.pow 3 (1 * 3⁻¹) = β at *
  have hW2 : (-9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) ^ 2 +
      18 * a * d ^ 2 * (-9 * a * d ^ 2 + I.root 3 2 * d *
        I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) = 12 * b ^ 3 * d ^ 3 := by
    linear_combination d ^ 2 * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2 ^ 2 * hs2 +
      3 * d ^ 2 * hR2
  generalize -9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2
      * d ^ 2) 2 = W at *
  generalize P.pow W 3⁻¹ = q at *
  obtain ⟨S, hS⟩ : ∃ S, S = α * (β * β) * b * d * (3 * q)⁻¹ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = q * (α * (β * β))⁻¹ := ⟨_, rfl⟩
  have e1 : S * T = b * d * 3⁻¹ := by rw [hS, hT]; field_simp
  have e2 : S ^ 3 = 2 * b ^ 3 * d ^ 3 * (3 * W)⁻¹ := by
    rw [show S ^ 3 = α ^ 3 * β ^ 3 * β ^ 3 * b ^ 3 * d ^ 3 * (27 * q ^ 3)⁻¹ by
      rw [hS]; field_simp; ring, hα, hβ, hq]
    field_simp
    ring
  have e3 : T ^ 3 = W * 18⁻¹ := by
    rw [show T ^ 3 = q ^ 3 * (α ^ 3 * β ^ 3 * β ^ 3)⁻¹ by rw [hT]; field_simp, hα, hβ, hq]
    norm_num
  have W0 : W ≠ 0 := hq ▸ pow_ne_zero 3 q0
  have e4 : S ^ 3 - T ^ 3 = a * d ^ 2 := by
    rw [e2, e3]
    field_simp
    linear_combination -3 * hW2
  have e5 : α * (α * β) * b ^ 2 * d ^ 2 * (3 * q ^ 2)⁻¹ = S ^ 2 := by
    rw [hS]
    field_simp
    linear_combination -hβ
  have e6 : q ^ 2 * (3 * (α * (α * β)))⁻¹ = T ^ 2 := by
    rw [hT]
    field_simp
    linear_combination hβ
  have e7 : α * b * d * (β * q)⁻¹ = S := by
    rw [hS]
    field_simp
    linear_combination -hβ
  have e8 : (S + -T + d * x) * (b * d * 3⁻¹ + S ^ 2 + T ^ 2 + -1 * d * (S + -T) * x +
      d ^ 2 * x ^ 2) = d ^ 2 * (a + b * x + d * x ^ 3) := by
    linear_combination e4 + (2 * d * x - (S - T)) * e1
  have e9 : -1 * q * (α * (β * β))⁻¹ = -T := by rw [hT]; ring
  have h1 := L.pow.ne_zero _ _ hF
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 (e8 ▸ mul_ne_zero (pow_ne_zero 2 hd) h1)
  rw [← hS, e9, e5, e6, e7]
  have p1 := L.int_pow (e := (k : 𝕜)) k h2 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h1 rfl rfl
  have p4 := L.int_pow (v := d) (e := 2 * (k : 𝕜)) (2 * k) hd (by push_cast; ring) rfl
  have h4 := zpow_ne_zero (2 * k) hd
  have h5 := congrArg (· ^ k) e8
  simp only [mul_zpow] at h5
  have e10 : (d ^ 2) ^ k = d ^ (2 * k) := by rw [zpow_mul, zpow_ofNat]
  rw [e10] at h5
  rw [p1.2, p2.2, p3.2, p4.2]
  refine ⟨⟨⟨h0, p1.1⟩, p2.1⟩, ⟨p4.1, h4⟩, ?_⟩
  generalize (S + -T + d * x) ^ k = A at *
  generalize (b * d * 3⁻¹ + S ^ 2 + T ^ 2 + -1 * d * (S + -T) * x + d ^ 2 * x ^ 2) ^ k = B at *
  generalize d ^ (2 * k) = D at *
  rw [one_mul, inv_mul_eq_div, div_eq_iff h4]
  linear_combination P.pow (e + f * x) m * h5


theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real := rule15_nondegenerate_linear NearLaws.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex := rule15_nondegenerate_linear NearLaws.complex

theorem rule18_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "p" = p at *
  obtain ⟨hK, hq, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow.ne_zero _ _ h2
  have e1 : (c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) *
      (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) ^ 2 =
        4 * (c ^ 2 + -1 * 3 * b * d) ^ 3 * (a + b * x + c * x ^ 2 + d * x ^ 3) := by
    linear_combination (-27 * a * d ^ 2 - 27 * b * d ^ 2 * x + c ^ 3 + 9 * c ^ 2 * d * x) * hq
  have h4 := e1 ▸ mul_ne_zero (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) (pow_ne_zero 3 hK)) h3
  have h5 := left_ne_zero_of_mul h4
  have h6 := pow_ne_zero_iff two_ne_zero |>.1 (right_ne_zero_of_mul h4)
  generalize c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x = U at *
  generalize b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x = V at *
  generalize a + b * x + c * x ^ 2 + d * x ^ 3 = T at *
  generalize c ^ 2 + -1 * 3 * b * d = K at *
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have p1 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (r := (V ^ (2 : ℕ)) ^ k) (2
      * k) h6 (by push_cast; ring) (by exact_mod_cast zpow_mul V 2 k)
  have p4 := L.int_pow (e := (k : 𝕜)) k h40 rfl rfl
  have p5 := L.int_pow (e := 3 * (k : 𝕜)) (r := (K ^ (3 : ℕ)) ^ k) (3
      * k) hK (by push_cast; ring) (by exact_mod_cast zpow_mul K 3 k)
  have h7 := mul_ne_zero (zpow_ne_zero k h40) (zpow_ne_zero k (pow_ne_zero 3 hK))
  rw [p1.2, p2.2, p3.2, p4.2, p5.2]
  refine ⟨⟨⟨h1, p2.1⟩, p3.1⟩, ⟨⟨p4.1, p5.1⟩, h7⟩, ?_⟩
  have e2 : U ^ k * (V ^ 2) ^ k = 4 ^ k * (K ^ 3) ^ k * T ^ k := by
    rw [← mul_zpow, ← mul_zpow, ← mul_zpow, e1]
  generalize U ^ k = U' at *
  generalize (V ^ 2) ^ k = V' at *
  generalize (4 : 𝕜) ^ k = r at *
  generalize (K ^ 3) ^ k = s at *
  have h8 := (mul_ne_zero_iff.1 h7)
  obtain ⟨h8, h9⟩ := h8
  field_simp
  linear_combination P.pow (e + f * x) m * e2

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_linear NearLaws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_linear NearLaws.complex

end

end OSR.Rubi.S1_3_1
