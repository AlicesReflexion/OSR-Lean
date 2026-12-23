module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_1_2_9.Proofs3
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
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Rubi.C1.S1_2_1.Lemmas
public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_1_4_r4 with non-degeneracy conditions (numerically checked) -/
def listRule4_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r4_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.eq (.app2 .add (.var "m") (.var "p")) (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 18632
  description := "RUBI 1.2.1.4 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#4"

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

theorem listRule4_nondegenerate_real : listRule4_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule4_nondegenerate.conditions listRule4_nondegenerate.body
    listRule4_nondegenerate.result listRule4_nondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "d" + env "e" * w) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4_nondegenerate, Defined, eval, Interp.real, hkkm, Toolkit.intValue_real_two] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4_nondegenerate, Defined, eval, Interp.real, hkkm, hkkn, Toolkit.intValue_real_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4_nondegenerate, Defined, eval, Interp.real, hkkm, hkkn, hkkp, Toolkit.intValue_real_two] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkm,
        (intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) listRule4_nondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kn < 0 → env "f" + env "g" * w ≠ 0) ∧
          (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [listRule4_nondegenerate, Defined, eval, Interp.real, hkkm, hkkn, hkkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hG, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "d" + env "e" * w ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : km + kp < 0 → env "d" + env "e" * w ≠ 0 := fun h => by
      by_cases hm : km < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, Interp.real, hkkn, hkkp, emp, Toolkit.intValue_real_neg_one]
    tauto
  · filter_upwards with w
    simp [listRule4_nondegenerate, Defined, recEnv]
  · simp only [listRule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) *
        (env "f" + env "g" * t) ^ kn *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkkn, hkkp, emp, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (listRule4_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule4_nondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [listRule4_nondegenerate, eval, recEnv]
    have hEF : eval Interp.real (Function.update env "x" t) listRule4_nondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "f" + env "g" * t) ^ kn *
        (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [listRule4_nondegenerate, eval, Interp.real, hkkm, hkkn, hkkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hG, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "d" + env "e" * t ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t) ^ km * (env "d" + env "e" * t) ^ kp =
        (env "d" + env "e" * t) ^ (km + kp) := by
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow, ← hmerge]
    ring

theorem listRule4_nondegenerate_complex : listRule4_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" listRule4_nondegenerate.conditions listRule4_nondegenerate.body
    listRule4_nondegenerate.result listRule4_nondegenerate.integrals
  intro env hc t hF
  have h0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] using h
  have hfac : ∀ w, env "a" + env "c" * w ^ 2 = (env "d" + env "e" * w) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w) := by
    intro w
    field_simp
    first
    | linear_combination w * hrel
    | linear_combination (-w) * hrel
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4_nondegenerate, Defined, eval, Interp.complex, hkkm, Toolkit.intValue_complex_two] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4_nondegenerate, Defined, eval, Interp.complex, hkkm, hkkn, Toolkit.intValue_complex_two] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4_nondegenerate, Defined, eval, Interp.complex, hkkm, hkkn, hkkp, Toolkit.intValue_complex_two] at h
  have emp : intValue? (env "m" + env "p") = some (km + kp) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkm,
        (intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) listRule4_nondegenerate.body →
      (km < 0 → env "d" + env "e" * w ≠ 0) ∧ (kn < 0 → env "f" + env "g" * w ≠ 0) ∧
          (kp < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [listRule4_nondegenerate, Defined, eval, Interp.complex, hkkm, hkkn, hkkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hL, hG, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ 2 ≠ 0 → env "d" + env "e" * w ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * w ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : km + kp < 0 → env "d" + env "e" * w ≠ 0 := fun h => by
      by_cases hm : km < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, Interp.complex, hkkn, hkkp, emp, Toolkit.intValue_complex_neg_one]
    tauto
  · filter_upwards with w
    simp [listRule4_nondegenerate, Defined, recEnv]
  · simp only [listRule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (km + kp) *
        (env "f" + env "g" * t) ^ kn *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t) ^ kp) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkkn, hkkp, emp, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (listRule4_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule4_nondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [listRule4_nondegenerate, eval, recEnv]
    have hEF : eval Interp.complex (Function.update env "x" t) listRule4_nondegenerate.body =
        (env "d" + env "e" * t) ^ km * (env "f" + env "g" * t) ^ kn *
        (env "a" + env "c" * t ^ 2) ^ kp := by
      simp [listRule4_nondegenerate, eval, Interp.complex, hkkm, hkkn, hkkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨hL, hG, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ 2 ≠ 0 → env "d" + env "e" * t ≠ 0 ∧ env "a" * (env "d")⁻¹ +
        env "c" * (env "e")⁻¹ * t ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t) ^ km * (env "d" + env "e" * t) ^ kp =
        (env "d" + env "e" * t) ^ (km + kp) := by
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow, ← hmerge]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.4 #1 when g (m + n + 3) ≠ 0 -/
def listRule1_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r1_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int (-1))))
  independent := ["b", "c", "f", "g", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0),
    .ne (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0)]
  priority := 7120
  description := "RUBI 1.2.1.4 #1 when g (m + n + 3) ≠ 0"
  provenance := S1_2_1.Helpers.integrationRec40_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.4 #1** with `g (m + n + 3) ≠ 0`. -/
theorem rubi1214r1Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule1_nondegenerate.conditions listRule1_nondegenerate.body
      listRule1_nondegenerate.result := by
  intro env hc t hF
  have hgK : env "g" * (env "m" + env "n" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0)) (by simp [listRule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq : env "c" * env "f" * (env "m" + 2) +
      -1 * env "b" * env "g" * (env "m" + env "n" + 3) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.int 0)) (by simp [listRule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1_nondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1_nondegenerate, Defined, eval, hkn] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hkm2 : I.toInt? (env "m" + 2) = some (k + 2) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkn1 : I.toInt? (env "n" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule1_nondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (q < 0 → env "f" + env "g" * w ≠ 0) := by
    intro w h
    simp [listRule1_nondegenerate, Defined, eval, hkm, hkn, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → w ≠ 0) → (q < 0 → env "f" + env "g" * w ≠ 0) →
      Defined I (Function.update env "x" w) listRule1_nondegenerate.result := by
    intro w h1 h2
    simp [listRule1_nondegenerate, Defined, eval, hkm2, hkn1, Toolkit.toInt_neg_one, hgK]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) listRule1_nondegenerate.result =
        env "c" * (w ^ (k + 2) * (env "f" + env "g" * w) ^ (q + 1)) *
          (env "g" * (env "m" + env "n" + 3))⁻¹ := by
      intro w
      simp [listRule1_nondegenerate, eval, hkm2, hkn1, Toolkit.toInt_neg_one, mul_assoc]
    have hEF : eval I (Function.update env "x" t) listRule1_nondegenerate.body =
        t ^ k * (env "f" + env "g" * t) ^ q * (env "b" * t + env "c" * t ^ 2) := by
      simp [listRule1_nondegenerate, eval, hkm, hkn, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) listRule1_nondegenerate.result) =
        fun w => env "c" * (w ^ (k + 2) * (env "f" + env "g" * w) ^ (q + 1)) *
          (env "g" * (env "m" + env "n" + 3))⁻¹ from funext hE]
    have hx2 : t ≠ 0 ∨ 0 ≤ k + 2 := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx0 : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "f" + env "g" * t ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "f" + env "g" * t ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    refine ((((hasDerivAt_zpow (k + 2) t hx2).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu)
        (((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")))).const_mul
          (env "c")).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show k + 2 - 1 = k + 1 by ring]
    rw [show k + 2 = k + 1 + 1 by ring, Toolkit.zpow_add_one_of _ _ hx1, Toolkit.zpow_add_one_of _ _ hx0,
      Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "f" + env "g" * t) ^ q = V
    generalize t ^ k = X
    rw [hm, hn] at hgK heq ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hgK]
    linear_combination (X * t * V) * heq

theorem listRule1_nondegenerate_real : listRule1_nondegenerate.Holds .real :=
  rubi1214r1Nondeg_holds Interp.real

theorem listRule1_nondegenerate_complex : listRule1_nondegenerate.Holds .complex :=
  rubi1214r1Nondeg_holds Interp.complex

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.4 #15: closed form. -/
theorem rubi1214r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule15.conditions
      listRule15.body listRule15.result := by
  intro env hcs t hF
  simp [listRule15, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, he1, -, he2, he3, hn2⟩ := hcs
  have hv2 : p = -m := by linear_combination he2
  subst hv2
  clear he2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (-m + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => f + g * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).congr_deriv
    ?_
  have hp1 : P.pow (a + c * t ^ 2) (-m + 1) = P.pow (a + c * t ^ 2) (-m) * (a + c * t ^ 2) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (-m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) (-m) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize P.pow (f + g * t) n = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : m + -n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem listRule15_fractional_real : listRule15.HoldsF .real :=
  rubi1214r15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule15_fractional_complex : listRule15.HoldsF .complex :=
  rubi1214r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_1_4.listRule3 _root_.OSR.Rubi.S1_1_1_4.listRule16
  _root_.OSR.Rubi.S1_1_1_4.listRule10 _root_.OSR.Rubi.S1_1_1_4.listRule12 _root_.OSR.Rubi.S1_1_1_4.listRule8
  _root_.OSR.Rubi.S1_1_1_4.listRule4 _root_.OSR.Rubi.S1_2_1_4List.listRule1 _root_.OSR.Rubi.S1_2_1_4List.listRule65
  _root_.OSR.Rubi.S1_2_1_4List.listRule66 _root_.OSR.Rubi.S1_2_1_4List.listRule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
theorem real_factors (a c z p : ℝ) (ha : Interp.real.lt 0 a) (hc : Interp.real.lt 0 c)
    (h : PowerExt.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.real.lt 0 (a * c⁻¹) ∧ PowerExt.real.powDefined z p ∧
      PowerExt.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [Interp.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem complex_factors (a c z p : ℂ) (ha : Interp.complex.lt 0 a)
    (hc : Interp.complex.lt 0 c)
    (h : PowerExt.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.complex.lt 0 (a * c⁻¹) ∧ PowerExt.complex.powDefined z p ∧
      PowerExt.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_1_4.listRule3 _root_.OSR.Rubi.S1_1_1_4.listRule16
  _root_.OSR.Rubi.S1_1_1_4.listRule10 _root_.OSR.Rubi.S1_1_1_4.listRule12 _root_.OSR.Rubi.S1_1_1_4.listRule8
  _root_.OSR.Rubi.S1_1_1_4.listRule4 _root_.OSR.Rubi.S1_2_1_4List.listRule1 _root_.OSR.Rubi.S1_2_1_4List.listRule65
  _root_.OSR.Rubi.S1_2_1_4List.listRule66 _root_.OSR.Rubi.S1_2_1_4List.listRule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #1: the integral of `x^m (f + g x)^n (b x + c x^2)` has one term. -/
theorem rubi1214r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule1_nondegenerate.conditions
      listRule1_nondegenerate.body
      listRule1_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule1_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, -, hg, hs0⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hXi := hX.mono fun x h => K.defined_add_two h
  refine ⟨⟨⟨hXi, hAi⟩, Or.inl ⟨hg, hs0⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_var hXi.self_of_nhds).const_mul c).mul
    (K.hasDerivAt_affine hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_two m hX0, K.pow_add_one n hA0]
  have key : c * t * ((m + 2) * (f + g * t) + (n + 1) * g * t) =
      g * (m + n + 3) * (b * t + c * t ^ 2) := by
    linear_combination t * h1
  generalize P.pow t m = X
  generalize P.pow (f + g * t) n = U
  trans X * U * (c * t * ((m + 2) * (f + g * t) + (n + 1) * g * t)) / (g * (m + n + 3))
  · generalize f + g * t = z at hA0 ⊢
    generalize m + n + 3 = s at hs0 ⊢
    field_simp
  · rw [key]
    generalize m + n + 3 = s at hs0 ⊢
    field_simp

theorem listRule1_nondegenerate_fractional_real : listRule1_nondegenerate.HoldsF .real :=
  rubi1214r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule1_nondegenerate_fractional_complex : listRule1_nondegenerate.HoldsF .complex :=
  rubi1214r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #4: `a + c x^2 = (d + e x) (a / d + c x / e)` when `c d^2 + a e^2 = 0`. -/
theorem rubi1214r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p) :
    AntiderivRecHoldsF I P "x" listRule4_nondegenerate.conditions
      listRule4_nondegenerate.body
      listRule4_nondegenerate.result listRule4_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule4_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hrel, h1, h2, -, hd, he⟩ := hcs
  obtain ⟨⟨hD, hM⟩, hA⟩ := hF
  have split (y : 𝕜) (h : P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
    by_cases hk : ∃ k, I.toInt? p = some k
    · obtain ⟨k, hk⟩ := hk
      obtain rfl := (I.toInt?_eq _ _).1 hk
      have h0 := K.ne_zero _ _ h
      refine ⟨K.int_defined _ k (left_ne_zero_of_mul h0),
        K.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
      simp only [K.pow_int, mul_zpow]
    · have ha := h1.resolve_left hk
      have hd1 := h2.resolve_left hk
      have hc : c = -(a * e ^ 2 * (d ^ 2)⁻¹) := by field_simp; linear_combination hrel
      have e1 : a * d⁻¹ + c * e⁻¹ * y = a * (d ^ 2)⁻¹ * (2 * d - (d + e * y)) := by
        rw [hc]; field_simp; ring
      have e2 : a * d⁻¹ + -(a * (d ^ 2)⁻¹) * (e * y) = a * d⁻¹ + c * e⁻¹ * y := by
        rw [hc]; field_simp
      rw [e1] at h
      obtain ⟨hq, d1, d2⟩ := factors a d (d + e * y) p ha hd1 h
      rw [← e1] at d2
      have h3 := (product d (a * d⁻¹) 1 (-(a * (d ^ 2)⁻¹)) (e * y) p (Or.inr hd1) (Or.inr hq)
        (by field_simp; ring) (by rwa [one_mul]) (by rwa [e2])).2
      rw [one_mul, e2] at h3
      exact ⟨d1, d2, h3⟩
  have eA (x : 𝕜) : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * x) m) (h₂ : P.powDefined (d + e * x) p) := by
    simpa using combine _ m p 1 h₁ h₂
  have hA' := hA.mono fun x h => split x (eA x ▸ h)
  refine ⟨⟨⟨(hD.and hA').mono fun x h => (hs x h.1 h.2.1).1, hM⟩, ⟨Or.inl hd, Or.inl he⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t, hA'.self_of_nhds.2.2]
  ring

theorem listRule4_nondegenerate_fractional_real : listRule4_nondegenerate.HoldsF .real :=
  rubi1214r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product real_factors

theorem listRule4_nondegenerate_fractional_complex : listRule4_nondegenerate.HoldsF .complex :=
  rubi1214r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product complex_factors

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

end OSR.Rubi.S1_2_1_4List

/-! ## Rules proved by a record with the same or weaker conditions -/

open OSR OSR.Calculus OSR.FractionalPower in
theorem OSR.Rubi.S1_2_1_4List.listRule19_old_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule19_old.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule65) rfl
    [.eq (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0),
      .eq (.app2 .mul (.var "c") (.app2 .add (.var "m") (.var "p"))) (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0)]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule19_old, OSR.Rubi.S1_1_2_9.rule65])
    (by
      intro env h
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
        (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0))
        (by simp [OSR.Rubi.S1_2_1_4List.listRule19_old])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "p")) (.int 0))
        (by simp [OSR.Rubi.S1_2_1_4List.listRule19_old])
      have h3 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S1_2_1_4List.listRule19_old])
      simp [CondF, DefinedF, evalF] at h1 h2 h3 ⊢
      have h4 := OrdCalc.complex.ne _ _ h3
      exact ⟨.inr h1, .inr h2, fun h => h4 (by linear_combination h)⟩)
    OSR.Rubi.S1_1_2_9.rule65_fractional_complex

open OSR OSR.Calculus OSR.FractionalPower in
theorem OSR.Rubi.S1_2_1_4List.listRule19_old_fractional_real : OSR.Rubi.S1_2_1_4List.listRule19_old.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule65) rfl
    [.eq (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0),
      .eq (.app2 .mul (.var "c") (.app2 .add (.var "m") (.var "p"))) (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0)]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule19_old, OSR.Rubi.S1_1_2_9.rule65])
    (by
      intro env h
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
        (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0))
        (by simp [OSR.Rubi.S1_2_1_4List.listRule19_old])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "p")) (.int 0))
        (by simp [OSR.Rubi.S1_2_1_4List.listRule19_old])
      have h3 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S1_2_1_4List.listRule19_old])
      simp [CondF, DefinedF, evalF] at h1 h2 h3 ⊢
      have h4 := OrdCalc.real.ne _ _ h3
      exact ⟨.inr h1, .inr h2, fun h => h4 (by linear_combination h)⟩)
    OSR.Rubi.S1_1_2_9.rule65_fractional_real

theorem OSR.Rubi.S1_2_1_4List.listRule1_complex : OSR.Rubi.S1_2_1_4List.listRule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule1, OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_4List.listRule1_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule1, OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule1_fractional_real : OSR.Rubi.S1_2_1_4List.listRule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule1, OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_4List.listRule1_real : OSR.Rubi.S1_2_1_4List.listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate) rfl [(.ne (.app2 .mul (.var "g") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule1, OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_4List.listRule1_nondegenerate_real

theorem OSR.Rubi.S1_2_1_4List.listRule4_complex : OSR.Rubi.S1_2_1_4List.listRule4.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule4, OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_4List.listRule4_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule4, OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule4_fractional_real : OSR.Rubi.S1_2_1_4List.listRule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule4, OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_4List.listRule4_real : OSR.Rubi.S1_2_1_4List.listRule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule4, OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule4_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions listRule3.body listRule3.result listRule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, ⟨k1, rfl⟩, -, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
          * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e
      * x) ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = ((b * e - c * d + c * e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H4)
  have hp3 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹
      * x) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (b * e - c * d + c * e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp2.1, H12⟩, ⟨H3, H4⟩, hp3.1⟩, ?_⟩
  ring

theorem listRule3_fractional_real : listRule3.HoldsF .real := listRule3_linear Laws.real

theorem listRule3_fractional_complex : listRule3.HoldsF .complex := listRule3_linear Laws.complex

theorem listRule5_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule5.conditions listRule5.body listRule5.result listRule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨H1, hq1, -, -, -, -, -, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H6
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1
      * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H5, H6⟩, hp1.1⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule5_fractional_real : listRule5.HoldsF .real := listRule5_linear Laws.real

theorem listRule5_fractional_complex : listRule5.HoldsF .complex := listRule5_linear Laws.complex

theorem listRule6_old_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule6_old.conditions listRule6_old.body listRule6_old.result listRule6_old.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule6_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, -, -, -, -, -, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H6, H4, H5⟩, hp1.1⟩, ?_⟩
  have hx1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x n = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule6_old_fractional_real : listRule6_old.HoldsF .real := listRule6_old_linear Laws.real

theorem listRule6_old_fractional_complex : listRule6_old.HoldsF .complex := listRule6_old_linear Laws.complex

theorem listRule7_old_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule7_old.conditions listRule7_old.body listRule7_old.result listRule7_old.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule7_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, -, ⟨k1, rfl⟩, -, ⟨k2, rfl⟩, -, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = ((b * e - c * d + c * e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H4)
  have hz1 : (b * e - c * d + c * e * x) ^ (-k1) = ((b * e - c * d + c * e
      * x) ^ k1)⁻¹ := zpow_shift (n := k1) hn2 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H4 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹) (e := -1
      * (k1 : 𝕜)) (r := ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (e ^ k1) ^ 2) (-k1) (hn3)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = (b * e - c * d + c * e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * (-k1) = 2 * k1 by ring, hz1, hz2])
  have hz3 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ k1 = (d + e * x) ^ k1 * (b
      * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3]
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p * ((d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨⟨H3, H4⟩, hp3.1⟩, hp2.1⟩, hp4.1⟩, ?_⟩
  have hx1 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx2 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize (f + g * x) ^ k2 = X3 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  field_simp

theorem listRule7_old_fractional_real : listRule7_old.HoldsF .real := listRule7_old_linear Laws.real

theorem listRule7_old_fractional_complex : listRule7_old.HoldsF .complex := listRule7_old_linear Laws.complex

theorem listRule8_old_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule8_old.conditions listRule8_old.body listRule8_old.result listRule8_old.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule8_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, -, rfl, ⟨k1, rfl⟩, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : d ^ (2 * k1) = (d ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜)) (r := (d ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := -(c * d ^ 2) / e ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * c ^ k1
      * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹) k1 (H6)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 = (-1 : 𝕜) * c * d ^ (2 : ℤ) * e ^ (-2 : ℤ) by (field_simp),
          mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d, ← zpow_mul e,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1, hz2])
  have hn2 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hb1 : (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ^ k1 = c ^ k1 * (-d + e * x) ^ k1 * (d + e
      * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
        * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2]
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (c ^ k1
      * (-d + e * x) ^ k1 * (d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d + -1 * e * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hp5 := L.int_pow (v := d + -1 * e * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-d + e
      * x) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show d + -1 * e * x = (-1 : 𝕜) * (-d + e * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hn4 : (-1 : 𝕜) ^ k1 * c ^ k1 * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (-1 : 𝕜) ^ k1 * c ^ k1 * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹ = ((-1 : 𝕜) ^ k1 * c ^ k1
        * (d ^ k1) ^ 2) / ((e ^ k1) ^ 2) by (generalize e ^ k1 = X7 at *; generalize c ^ k1 = X6 at *; generalize (-1 : 𝕜) ^ k1 = X5 at *; generalize d ^ k1 = X4 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (zpow_ne_zero k1 H2))) (pow_ne_zero _ (zpow_ne_zero k1 H3))
  refine ⟨⟨⟨H9, hp4.1⟩, hp5.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp2.1, hp3.1, hn4⟩,
      ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
    have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
    generalize P.pow (0 + g * x) n = X1 at *
    generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
    generalize (d + e * x) ^ k1 = X3 at *
    generalize d ^ k1 = X4 at *
    generalize c ^ k1 = X6 at *
    generalize e ^ k1 = X7 at *
    generalize (-d + e * x) ^ k1 = X8 at *
    field_simp
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
    have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
    generalize P.pow (0 + g * x) n = X1 at *
    generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
    generalize (d + e * x) ^ k1 = X3 at *
    generalize d ^ k1 = X4 at *
    generalize c ^ k1 = X6 at *
    generalize e ^ k1 = X7 at *
    generalize (-d + e * x) ^ k1 = X8 at *
    field_simp

theorem listRule8_old_fractional_real : listRule8_old.HoldsF .real := listRule8_old_linear Laws.real

theorem listRule8_old_fractional_complex : listRule8_old.HoldsF .complex := listRule8_old_linear Laws.complex

theorem listRule9_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule9.conditions listRule9.body listRule9.result listRule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule9, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, -, ⟨k1, rfl⟩, -, ⟨k2, rfl⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : d ^ (2 * k1) = (d ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜)) (r := (d ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.int_pow (v := -(c * d ^ 2) / e ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * c ^ k1
      * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹) k1 (H7)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 = (-1 : 𝕜) * c * d ^ (2 : ℤ) * e ^ (-2 : ℤ) by (field_simp),
          mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d, ← zpow_mul e,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1, hz2])
  have hn2 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hb1 : (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ^ k1 = c ^ k1 * (-d + e * x) ^ k1 * (d + e
      * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
        * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2]
  have hp5 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (c ^ k1
      * (-d + e * x) ^ k1 * (d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d + -1 * e * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hp6 := L.int_pow (v := d + -1 * e * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-d + e
      * x) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show d + -1 * e * x = (-1 : 𝕜) * (-d + e * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hn4 : (-1 : 𝕜) ^ k1 * c ^ k1 * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (-1 : 𝕜) ^ k1 * c ^ k1 * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹ = ((-1 : 𝕜) ^ k1 * c ^ k1
        * (d ^ k1) ^ 2) / ((e ^ k1) ^ 2) by (generalize e ^ k1 = X7 at *; generalize c ^ k1 = X6 at *; generalize (-1 : 𝕜) ^ k1 = X5 at *; generalize d ^ k1 = X4 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 H8))) (pow_ne_zero _ (zpow_ne_zero k1 H2))) (pow_ne_zero _ (zpow_ne_zero k1 H3))
  refine ⟨⟨⟨hp2.1, hp5.1⟩, hp6.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp3.1, hp4.1, hn4⟩,
      ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
    have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
    generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
    generalize (d + e * x) ^ k1 = X2 at *
    generalize (f + g * x) ^ k2 = X3 at *
    generalize d ^ k1 = X4 at *
    generalize c ^ k1 = X6 at *
    generalize e ^ k1 = X7 at *
    generalize (-d + e * x) ^ k1 = X8 at *
    field_simp
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
    have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
    generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
    generalize (d + e * x) ^ k1 = X2 at *
    generalize (f + g * x) ^ k2 = X3 at *
    generalize d ^ k1 = X4 at *
    generalize c ^ k1 = X6 at *
    generalize e ^ k1 = X7 at *
    generalize (-d + e * x) ^ k1 = X8 at *
    field_simp

theorem listRule9_fractional_real : listRule9.HoldsF .real := listRule9_linear Laws.real

theorem listRule9_fractional_complex : listRule9.HoldsF .complex := listRule9_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule10_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule10.conditions listRule10.body listRule10.result
        listRule10.integrals := by
  refine L.reduction (derivative% listRule10) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule10, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, hq1, Ho1, ⟨k1, rfl⟩, Hg1, ⟨k2, hi1⟩, Ho2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H7
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : (k1 : 𝕜) - (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Hg1 Ho2
      (by push_cast; linear_combination h)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H2 (by
    rw [show b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b
        * e - 2 * c * d) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn4 : e * (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2)
      * c) * (d + e * x) ≠ 0 := by
    rw [show e * (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2)
        * c) * (d + e * x) = ((-1) * ((k1 : 𝕜) - (k2 : 𝕜)) * (b * e - 2 * c * d) ^ 2 * (d + e
        * x)) / (2 * e) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2))
        (pow_ne_zero _ hn3)) (H10)) (mul_ne_zero (by norm_num) (H7))
  have hn5 : d * e * (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (b ^ 2 + -1 * 4 * (d * (b * e - c
      * d) / e ^ 2) * c) ≠ 0 := by
    rw [show d * e * (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (b ^ 2 + -1 * 4 * (d * (b * e - c
        * d) / e ^ 2) * c) = ((-1) * ((k1 : 𝕜) - (k2 : 𝕜)) * d * (b * e - 2 * c * d) ^ 2) / (2
        * e) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H6))
        (pow_ne_zero _ hn3)) (mul_ne_zero (by norm_num) (H7))
  refine ⟨⟨hp5.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 ≠ 0 := by
    rw [show -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 = (-1 / 2) * ((k1 : 𝕜) - (k2 : 𝕜)) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = D3 at *
  generalize eD4 : d + e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem listRule10_fractional_real : listRule10.HoldsF .real := listRule10_reduction Laws.real .real

theorem listRule10_fractional_complex : listRule10.HoldsF .complex :=
    listRule10_reduction Laws.complex .complex

theorem listRule13_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule13.conditions listRule13.body listRule13.result
        listRule13.integrals := by
  refine L.reduction (derivative% listRule13) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, hq1, Ho1, ⟨k1, rfl⟩, -, ⟨k2, hi1⟩, Ho2, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H6
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : (f + g * x) ^ (k1 + 1) = (f + g * x) ^ k1 * (f + g
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + 1) (r := (f + g * x) ^ k1 * (f + g
      * x)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + 1 + -1) (r := (f + g
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hp5 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : d * g - e * f ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : (k1 : 𝕜) - (k2 : 𝕜) ≠ 0 := fun h => Ho1 ⟨0,
      by push_cast; linear_combination (-1 / 2) * h⟩
  have hn4 : 2 * (-(c * d ^ 2) / e ^ 2) * (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (e * f + -1 * d * g)
      * (d + e * x) ≠ 0 := by
    rw [show 2 * (-(c * d ^ 2) / e ^ 2) * (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (e * f + -1 * d * g)
        * (d + e * x) = ((-1) * (d * g - e * f) * ((k1 : 𝕜) - (k2 : 𝕜)) * c * d ^ 2 * (d + e
        * x)) / (e ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn2)) (hn3)) (H4)) (pow_ne_zero _ H5)) (H9)) (pow_ne_zero _ H6)
  have hn5 : (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * 2 * c * d * (e * f + -1 * d * g) ≠ 0 := by
    rw [show (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * 2 * c * d * (e * f + -1 * d
        * g) = ((k1 : 𝕜) - (k2 : 𝕜)) * c * d * (d * g - e * f) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn3) (H4)) (H5)) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hn6 : -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 ≠ 0 := by
    rw [show -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 = (-1 / 2) * ((k1 : 𝕜) - (k2 : 𝕜)) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn3)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize eD1 : -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 = D1 at *
  generalize eD2 : e * f + -1 * d * g = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule13_fractional_real : listRule13.HoldsF .real := listRule13_reduction Laws.real

theorem listRule13_fractional_complex : listRule13.HoldsF .complex :=
    listRule13_reduction Laws.complex

theorem listRule18_old_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule18_old.conditions listRule18_old.body listRule18_old.result
        listRule18_old.integrals := by
  refine L.reduction (derivative% listRule18_old) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule18_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, Ho1, hq2, Hg1, Ho2, -, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (-p) + -1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + e * x) (e := (-p) + 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1
      * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : g * (n + 1) ≠ 0 := by
    rw [show g * (n + 1) = g * (n + 1) by ring]
    exact mul_ne_zero (H6) (hn2)
  have hn4 : e * g * (n + 1) ≠ 0 := by
    rw [show e * g * (n + 1) = e * g * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H6)) (hn2)
  refine ⟨⟨⟨hp5.1, hp1.1⟩, hp6.1⟩, ⟨⟨⟨⟨H9, hp1.1⟩, H11⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule18_old_fractional_real : listRule18_old.HoldsF .real :=
    listRule18_old_reduction Laws.real .real

theorem listRule18_old_fractional_complex : listRule18_old.HoldsF .complex :=
    listRule18_old_reduction Laws.complex .complex

theorem listRule20_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule20.conditions listRule20.body listRule20.result
        listRule20.integrals := by
  refine L.reduction (derivative% listRule20) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, Ho1, hq2, Hg1, H3, -, -, -, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (-p) + -1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + e * x) (e := (-p) + 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1
      * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + p + 1 ≠ 0 := fun h => H3 (by linear_combination -1 * h)
  have hn3 : g * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show g * ((-p) + -1 * n + -1 * 1) = (-1) * g * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn2)
  have hn4 : e ^ 2 * g * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show e ^ 2 * g * ((-p) + -1 * n + -1 * 1) = (-1) * g * e ^ 2 * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (pow_ne_zero _ H5)) (hn2)
  refine ⟨⟨⟨hp5.1, H12⟩, hp6.1⟩, ⟨⟨⟨⟨H11, hp1.1⟩, H13⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn5 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule20_fractional_real : listRule20.HoldsF .real := listRule20_reduction Laws.real

theorem listRule20_fractional_complex : listRule20.HoldsF .complex :=
    listRule20_reduction Laws.complex

theorem listRule21_old_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule21_old.conditions listRule21_old.body listRule21_old.result
        listRule21_old.integrals := by
  refine L.reduction (derivative% listRule21_old) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule21_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, Ho1, hq2, Hg1, H2, -, -, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (-p) + -1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + -1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + e * x) (e := (-p) + 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : n + p + 1 ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hn3 : g * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show g * ((-p) + -1 * n + -1 * 1) = (-1) * g * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn2)
  have hn4 : e ^ 2 * g * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show e ^ 2 * g * ((-p) + -1 * n + -1 * 1) = (-1) * g * e ^ 2 * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (pow_ne_zero _ H4)) (hn2)
  refine ⟨⟨⟨hp5.1, H11⟩, hp6.1⟩, ⟨⟨⟨⟨H10, hp1.1⟩, H12⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn5 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule21_old_fractional_real : listRule21_old.HoldsF .real :=
    listRule21_old_reduction Laws.real

theorem listRule21_old_fractional_complex : listRule21_old.HoldsF .complex :=
    listRule21_old_reduction Laws.complex

theorem listRule22_old_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule22_old.conditions listRule22_old.body listRule22_old.result
        listRule22_old.integrals := by
  refine L.reduction (derivative% listRule22_old) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule22_old, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, Ho1, hq2, Ho2, Hg1, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : c * (p + 1) ≠ 0 := by
    rw [show c * (p + 1) = c * (p + 1) by ring]
    exact mul_ne_zero (H8) (hn2)
  refine ⟨⟨⟨hp1.1, hp6.1⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H10⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule22_old_fractional_real : listRule22_old.HoldsF .real :=
    listRule22_old_reduction Laws.real .real

theorem listRule22_old_fractional_complex : listRule22_old.HoldsF .complex :=
    listRule22_old_reduction Laws.complex .complex

theorem listRule23_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule23.conditions listRule23.body listRule23.result
        listRule23.integrals := by
  refine L.reduction (derivative% listRule23) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule23, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, Ho1, hq2, Ho2, Hg1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : c * (p + 1) ≠ 0 := by
    rw [show c * (p + 1) = c * (p + 1) by ring]
    exact mul_ne_zero (H7) (hn2)
  refine ⟨⟨⟨hp1.1, hp6.1⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H9⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule23_fractional_real : listRule23.HoldsF .real := listRule23_reduction Laws.real .real

theorem listRule23_fractional_complex : listRule23.HoldsF .complex :=
    listRule23_reduction Laws.complex .complex

/-- `listRule24_old` where the denominators of the result are not zero. -/
def listRule24_old_nondegenerate : CRule := {listRule24_old with
  id := listRule24_old.id ++ "_nondegenerate"
  conditions := listRule24_old.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul
      (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "e")) (.var "f"))) (.int 0)]}

theorem listRule24_old_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule24_old_nondegenerate.conditions
        listRule24_old_nondegenerate.body listRule24_old_nondegenerate.result
        listRule24_old_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule24_old_nondegenerate) rfl
      (by decide) fun env hc x hF => ?_
  simp only [listRule24_old_nondegenerate, listRule24_old, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, hq1, Ho1, hq2, Ho2, -, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : (p + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show (p + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (b * e * g - c * d
        * g - c * e * f) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H12⟩, hp3.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule24_old_nondegenerate_fractional_real : listRule24_old_nondegenerate.HoldsF .real :=
    listRule24_old_nondegenerate_reduction Laws.real .real

theorem listRule24_old_nondegenerate_fractional_complex : listRule24_old_nondegenerate.HoldsF
    .complex := listRule24_old_nondegenerate_reduction Laws.complex .complex

/-- `listRule25_old` where the denominators of the result are not zero. -/
def listRule25_old_nondegenerate : CRule := {listRule25_old with
  id := listRule25_old.id ++ "_nondegenerate"
  conditions := listRule25_old.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "d") (.var "g"))
      (.app2 .mul (.var "e") (.var "f"))) (.int 0)]}

theorem listRule25_old_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule25_old_nondegenerate.conditions
        listRule25_old_nondegenerate.body listRule25_old_nondegenerate.result
        listRule25_old_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule25_old_nondegenerate) rfl
      (by decide) fun env hc x hF => ?_
  simp only [listRule25_old_nondegenerate, listRule25_old, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, Ho1, hq2, Ho2, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p)
      * ((d + e * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c
      * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : c * (p + 1) * (e * f + d * g) ≠ 0 := by
    rw [show c * (p + 1) * (e * f + d * g) = (d * g + e * f) * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H9) (H8)) (hn2)
  refine ⟨⟨⟨hp1.1, H11⟩, hp3.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : e * f + d * g ≠ 0 := fun h => H9 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : e * f + d * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule25_old_nondegenerate_fractional_real : listRule25_old_nondegenerate.HoldsF .real :=
    listRule25_old_nondegenerate_reduction Laws.real .real

theorem listRule25_old_nondegenerate_fractional_complex : listRule25_old_nondegenerate.HoldsF
    .complex := listRule25_old_nondegenerate_reduction Laws.complex .complex

theorem listRule12_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule12.conditions listRule12.body listRule12.result
        listRule12.integrals := by
  refine L.reduction (derivative% listRule12) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, hq1, Ho1, ⟨k1, rfl⟩, -, ⟨k2, hi1⟩, Ho2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H7
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : (f + g * x) ^ (k1 + 1) = (f + g * x) ^ k1 * (f + g
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + 1) (r := (f + g * x) ^ k1 * (f + g
      * x)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + 1 + -1) (r := (f + g
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + -1) (r := P.pow (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (d * (b * e - c
      * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : d * g - e * f ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : (k1 : 𝕜) - (k2 : 𝕜) ≠ 0 := fun h => Ho1 ⟨0,
      by push_cast; linear_combination (-1 / 2) * h⟩
  have hn4 : b * e - 2 * c * d ≠ 0 := fun h => H2 (by
    rw [show b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b
        * e - 2 * c * d) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn5 : (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (2 * c * d + -1 * b * e) * (e * f + -1 * d
      * g) ≠ 0 := by
    rw [show (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) * (2 * c * d + -1 * b * e) * (e * f + -1 * d
        * g) = (-1 / 2) * (d * g - e * f) * ((k1 : 𝕜) - (k2 : 𝕜)) * (b * e - 2 * c
        * d) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (hn4)
  refine ⟨⟨hp1.1, H9⟩, ⟨⟨⟨hp2.1, H9⟩, hn5⟩, hn5⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 ≠ 0 := by
    rw [show -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 = (-1 / 2) * ((k1 : 𝕜) - (k2 : 𝕜)) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn7 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn4 (by linear_combination -h)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (-(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : -(k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  generalize eD4 : e * f + -1 * d * g = D4 at *
  generalize eD5 : d + e * x = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem listRule12_fractional_real : listRule12.HoldsF .real := listRule12_reduction Laws.real

theorem listRule12_fractional_complex : listRule12.HoldsF .complex :=
    listRule12_reduction Laws.complex

end

end OSR.Rubi.S1_2_1_4List
