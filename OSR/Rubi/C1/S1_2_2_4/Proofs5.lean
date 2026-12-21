module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec14
public import OSR.Toolkit.IntegrationRec51
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_2_4
public import OSR.Toolkit.Section1_4StatedCounterexamplesMore

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_4

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_2_2_4_r12 with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def listRule12_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r12_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "q", "m", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9011
  description := "rubi_1_2_2_4_r12 with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#12"

/-- rubi_1_2_2_4_r11 with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def listRule11_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r11_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9025
  description := "rubi_1_2_2_4_r11 with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 1, e = 1, f = 1, m = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1224r11_counterexample_real and rubi1224r11_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule11_counterexample_real : ¬ listRule11.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule11.conditions listRule11.body listRule11.result listRule11.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [listRule11, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule11, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨listRule11.integrals[0]!, by simp [listRule11], ?_⟩
  intro h
  simp [listRule11, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 1, e = 1, f = 1, m = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1224r11_counterexample_real and rubi1224r11_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule11_counterexample_complex : ¬ listRule11.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule11.conditions listRule11.body listRule11.result listRule11.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "b" ∨ s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [listRule11, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule11, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨listRule11.integrals[0]!, by simp [listRule11], ?_⟩
  intro h
  simp [listRule11, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at e = 1, f = 1, m = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1224r12_counterexample_real and rubi1224r12_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule12_counterexample_real : ¬ listRule12.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule12.conditions listRule12.body listRule12.result listRule12.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [listRule12, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule12, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨listRule12.integrals[0]!, by simp [listRule12], ?_⟩
  intro h
  simp [listRule12, Defined, eval, Interp.real, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

/-- counterexample: at e = 1, f = 1, m = 1, p = 1, q = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the residual integrand 1 is not defined at x = 1 (Lean theorems rubi1224r12_counterexample_real and rubi1224r12_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule12_counterexample_complex : ¬ listRule12.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule12.conditions listRule12.body listRule12.result listRule12.integrals
  refine not_antiderivRecHolds_integrand (fun s => if s = "e" ∨ s = "f" ∨ s = "m" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [listRule12, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule12, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec14_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ⟨listRule12.integrals[0]!, by simp [listRule12], ?_⟩
  intro h
  simp [listRule12, Defined, eval, Interp.complex, Toolkit.integrationRec14_iv0, Toolkit.integrationRec14_iv1, Toolkit.integrationRec14_iv2, Toolkit.integrationRec14_iv3, Toolkit.integrationRec14_iv4, Toolkit.integrationRec14_ivm1, Toolkit.integrationRec14_ivm2, Toolkit.integrationRec14_ivm3, Toolkit.integrationRec14_ivnat, Toolkit.integrationRec14_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **listRule11_nondegenerate** with `d ≠ 0` and `e ≠ 0`: the quartic factors as `(d + e x²) (a/d + c x²/e)`. -/
theorem rubi1224r11Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule11_nondegenerate.conditions listRule11_nondegenerate.body listRule11_nondegenerate.result listRule11_nondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec51_toInt?_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = (env "d" + env "e" * w ^ 2) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ 2 - env "b" * w ^ 2 * env "e" * (env "e")⁻¹) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ 2 - env "b" * w ^ 2) * hei - env "a" * hdi - env "c" * w ^ 4 * hei
  rcases hkf : I.toInt? (env "m") with _ | k0
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, hkf] at h
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule11_nondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "q" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule11_nondegenerate.body →
      (k0 < 0 → env "f" ≠ 0 ∧ w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [listRule11_nondegenerate, Defined, eval, hkf, hkm, hkp, Toolkit.integrationRec51_toInt?_two, Toolkit.integrationRec51_toInt?_four] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0', h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkf, hkmp, hkp, Toolkit.integrationRec51_toInt?_neg_one, Toolkit.integrationRec51_toInt?_two, hd, he]
    refine ⟨⟨h0', fun hkq hD0 => ?_⟩, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [listRule11_nondegenerate, Defined, eval, recEnv]
  · simp only [listRule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule11_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule11_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [listRule11_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule11_nondegenerate, eval, hkf, hkm, hkp, hkmp, Toolkit.integrationRec51_toInt?_neg_one, Toolkit.integrationRec51_toInt?_two, Toolkit.integrationRec51_toInt?_four]
    have hz : (env "d" + env "e" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ 2) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.2.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow (env "d" + env "e" * t ^ 2) _ q, zpow_add' hz]
    ring

theorem listRule11_nondegenerate_real : listRule11_nondegenerate.Holds .real :=
  rubi1224r11Nondeg_holds Interp.real

theorem listRule11_nondegenerate_complex : listRule11_nondegenerate.Holds .complex :=
  rubi1224r11Nondeg_holds Interp.complex

/-- **listRule12_nondegenerate** with `d ≠ 0` and `e ≠ 0`: the quartic factors as `(d + e x²) (a/d + c x²/e)`. -/
theorem rubi1224r12Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule12_nondegenerate.conditions listRule12_nondegenerate.body listRule12_nondegenerate.result listRule12_nondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec51_toInt?_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "c" * w ^ 4) = (env "d" + env "e" * w ^ 2) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ 2) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ 2) * hei - env "a" * hdi - env "c" * w ^ 4 * hei
  rcases hkf : I.toInt? (env "m") with _ | k0
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule12_nondegenerate, Defined, eval, hkf] at h
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule12_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule12_nondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "q" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule12_nondegenerate.body →
      (k0 < 0 → env "f" ≠ 0 ∧ w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [listRule12_nondegenerate, Defined, eval, hkf, hkm, hkp, Toolkit.integrationRec51_toInt?_two, Toolkit.integrationRec51_toInt?_four] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0', h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkf, hkmp, hkp, Toolkit.integrationRec51_toInt?_neg_one, Toolkit.integrationRec51_toInt?_two, hd, he]
    refine ⟨⟨h0', fun hkq hD0 => ?_⟩, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [listRule12_nondegenerate, Defined, eval, recEnv]
  · simp only [listRule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule12_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule12_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [listRule12_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule12_nondegenerate, eval, hkf, hkm, hkp, hkmp, Toolkit.integrationRec51_toInt?_neg_one, Toolkit.integrationRec51_toInt?_two, Toolkit.integrationRec51_toInt?_four]
    have hz : (env "d" + env "e" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ 2) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.2.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow (env "d" + env "e" * t ^ 2) _ q, zpow_add' hz]
    ring

theorem listRule12_nondegenerate_real : listRule12_nondegenerate.Holds .real :=
  rubi1224r12Nondeg_holds Interp.real

theorem listRule12_nondegenerate_complex : listRule12_nondegenerate.Holds .complex :=
  rubi1224r12Nondeg_holds Interp.complex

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

/-- 1.2.2.4 #39 fails over `ℝ` at `c = 0`, `m = 4`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule39_fractional_counterexample_real : ¬listRule39.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule39 h (by simp [listRule39, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 4 else if s = "q" then 1 / 2 else 1)
    (by real_defined [listRule39, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule39, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule39, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.4 #40 fails over `ℝ` at `c = 0` and `e = 0`, `m = 5`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem listRule40_fractional_counterexample_real : ¬listRule40.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule40 h (by simp [listRule40, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 5 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [listRule40, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule40, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule40, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.4 #41 fails over `ℝ` at `c = 0`, `m = 5 / 2`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule41_fractional_counterexample_real : ¬listRule41.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule41 h (by simp [listRule41, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 5 / 2 else if s = "q" then 3 / 2 else 1)
    (by real_defined [listRule41, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule41, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule41, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.4 #42 fails over `ℝ` at `c = 0`, `m = 2`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule42_fractional_counterexample_real : ¬listRule42.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule42 h (by simp [listRule42, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 2 else if s = "q" then 3 / 2 else 1)
    (by real_defined [listRule42, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule42, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule42, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.4 #43 fails over `ℝ` at `a = 0` and `d = 0`, `m = -1`, `q = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem listRule43_fractional_counterexample_real : ¬listRule43.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule43 h (by simp [listRule43, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -1 else if s = "q" then
      1 / 2 else 1)
    (by real_defined [listRule43, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule43, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule43, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.4 #44 fails over `ℝ` at `a = 0`, `m = -3`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule44_fractional_counterexample_real : ¬listRule44.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule44 h (by simp [listRule44, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -3 else if s = "q" then 1 / 2 else 1)
    (by real_defined [listRule44, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule44, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule44, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.4 #45 fails over `ℝ` at `c = 0`, `m = 4`, `q = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule45_fractional_counterexample_real : ¬listRule45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule45 h (by simp [listRule45, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 4 else if s = "q" then -3 / 2 else 1)
    (by real_defined [listRule45, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule45, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule45, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.4 #46 fails over `ℝ` at `c = 0` and `e = 0`, `m = 5`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem listRule46_fractional_counterexample_real : ¬listRule46.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule46 h (by simp [listRule46, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 5 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [listRule46, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule46, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule46, S1_2.halves, S1_2.rats] at hΦ

/-- 1.2.2.4 #48 fails over `ℝ` at `c = 0` and `e = 0`, `m = 3`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem listRule48_fractional_counterexample_real : ¬listRule48.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule48 h (by simp [listRule48, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 3 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [listRule48, S1_2.halves, S1_2.rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule48, h0, h0.ne', pow_pos h0 2, S1_2.halves, S1_2.rats])
  real_defined [listRule48, S1_2.halves, S1_2.rats] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #73: rewriting as the same integral. -/
theorem rubi1224r73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule105.conditions
      rule105.body rule105.result
      rule105.integrals := by
  intro env hcs t hF
  simp [rule105, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule105_fractional_real : rule105.HoldsF .real :=
  rubi1224r73_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule105_fractional_complex : rule105.HoldsF .complex :=
  rubi1224r73_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #74: rewriting as the same integral. -/
theorem rubi1224r74_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule106.conditions
      rule106.body rule106.result
      rule106.integrals := by
  intro env hcs t hF
  simp [rule106, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule106_fractional_real : rule106.HoldsF .real :=
  rubi1224r74_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule106_fractional_complex : rule106.HoldsF .complex :=
  rubi1224r74_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #76: rewriting as the same integral. -/
theorem rubi1224r76_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule108.conditions
      rule108.body rule108.result
      rule108.integrals := by
  intro env _ t hF
  simp [rule108, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule108_fractional_real : rule108.HoldsF .real :=
  rubi1224r76_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule108_fractional_complex : rule108.HoldsF .complex :=
  rubi1224r76_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #77: rewriting as the same integral. -/
theorem rubi1224r77_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule109.conditions
      rule109.body rule109.result
      rule109.integrals := by
  intro env _ t hF
  simp [rule109, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule109_fractional_real : rule109.HoldsF .real :=
  rubi1224r77_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule109_fractional_complex : rule109.HoldsF .complex :=
  rubi1224r77_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #53: rewriting as the same integral. -/
theorem rubi1224r53_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule53.conditions
      listRule53.body listRule53.result
      listRule53.integrals := by
  intro env hcs t hF
  simp [listRule53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem listRule53_fractional_real : listRule53.HoldsF .real :=
  rubi1224r53_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule53_fractional_complex : listRule53.HoldsF .complex :=
  rubi1224r53_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #54: rewriting as the same integral. -/
theorem rubi1224r54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule54.conditions
      listRule54.body listRule54.result
      listRule54.integrals := by
  intro env hcs t hF
  simp [listRule54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem listRule54_fractional_real : listRule54.HoldsF .real :=
  rubi1224r54_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule54_fractional_complex : listRule54.HoldsF .complex :=
  rubi1224r54_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r39` with the condition `c ≠ 0`. -/
def listRule39_nondegenerate : CRule :=
  { listRule39 with
    id := listRule39.id ++ "_nondegenerate"
    conditions := listRule39.conditions ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #39: splitting into two integrals. -/
theorem rubi1224r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule39_nondegenerate.conditions
      listRule39_nondegenerate.body
        listRule39_nondegenerate.result
      listRule39_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule39_nondegenerate, listRule39, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem listRule39_nondegenerate_fractional_real : listRule39_nondegenerate.HoldsF .real
  :=
  rubi1224r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule39_nondegenerate_fractional_complex : listRule39_nondegenerate.HoldsF
  .complex :=
  rubi1224r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r40` with the condition `c ≠ 0`. -/
def listRule40_nondegenerate : CRule :=
  { listRule40 with
    id := listRule40.id ++ "_nondegenerate"
    conditions := listRule40.conditions ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #40: splitting into two integrals. -/
theorem rubi1224r40Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule40_nondegenerate.conditions
      listRule40_nondegenerate.body
        listRule40_nondegenerate.result
      listRule40_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule40_nondegenerate, listRule40, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (f * t) (m + (-4)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem listRule40_nondegenerate_fractional_real : listRule40_nondegenerate.HoldsF .real
  :=
  rubi1224r40Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule40_nondegenerate_fractional_complex : listRule40_nondegenerate.HoldsF
  .complex :=
  rubi1224r40Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r41` with the condition `c ≠ 0`. -/
def listRule41_nondegenerate : CRule :=
  { listRule41 with
    id := listRule41.id ++ "_nondegenerate"
    conditions := listRule41.conditions ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #41: splitting into two integrals. -/
theorem rubi1224r41Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule41_nondegenerate.conditions
      listRule41_nondegenerate.body
        listRule41_nondegenerate.result
      listRule41_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule41_nondegenerate, listRule41, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, hl1, -, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem listRule41_nondegenerate_fractional_real : listRule41_nondegenerate.HoldsF .real
  :=
  rubi1224r41Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real S1_2.section1StatedVariantProofsH_real_ord

theorem listRule41_nondegenerate_fractional_complex : listRule41_nondegenerate.HoldsF
  .complex :=
  rubi1224r41Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    S1_2.section1StatedVariantProofsH_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi1224r42` with the condition `c ≠ 0`. -/
def listRule42_nondegenerate : CRule :=
  { listRule42 with
    id := listRule42.id ++ "_nondegenerate"
    conditions := listRule42.conditions ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #42: splitting into two integrals. -/
theorem rubi1224r42Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule42_nondegenerate.conditions
      listRule42_nondegenerate.body
        listRule42_nondegenerate.result
      listRule42_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule42_nondegenerate, listRule42, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, hl1, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem listRule42_nondegenerate_fractional_real : listRule42_nondegenerate.HoldsF .real
  :=
  rubi1224r42Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real S1_2.section1StatedVariantProofsH_real_ord

theorem listRule42_nondegenerate_fractional_complex : listRule42_nondegenerate.HoldsF
  .complex :=
  rubi1224r42Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    S1_2.section1StatedVariantProofsH_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi1224r43` with the condition `a ≠ 0`. -/
def listRule43_nondegenerate : CRule :=
  { listRule43 with
    id := listRule43.id ++ "_nondegenerate"
    conditions := listRule43.conditions ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #43: splitting into two integrals. -/
theorem rubi1224r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule43_nondegenerate.conditions
      listRule43_nondegenerate.body
        listRule43_nondegenerate.result
      listRule43_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule43_nondegenerate, listRule43, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem listRule43_nondegenerate_fractional_real : listRule43_nondegenerate.HoldsF .real
  :=
  rubi1224r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule43_nondegenerate_fractional_complex : listRule43_nondegenerate.HoldsF
  .complex :=
  rubi1224r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r44` with the condition `a ≠ 0`. -/
def listRule44_nondegenerate : CRule :=
  { listRule44 with
    id := listRule44.id ++ "_nondegenerate"
    conditions := listRule44.conditions ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #44: splitting into two integrals. -/
theorem rubi1224r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule44_nondegenerate.conditions
      listRule44_nondegenerate.body
        listRule44_nondegenerate.result
      listRule44_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule44_nondegenerate, listRule44, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem listRule44_nondegenerate_fractional_real : listRule44_nondegenerate.HoldsF .real
  :=
  rubi1224r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule44_nondegenerate_fractional_complex : listRule44_nondegenerate.HoldsF
  .complex :=
  rubi1224r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r45` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def listRule45_nondegenerate : CRule :=
  { listRule45 with
    id := listRule45.id ++ "_nondegenerate"
    conditions := listRule45.conditions ++ [.ne (.app2 .add (.app2 .add
      (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul
      (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e")
      (.int 2)))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #45: splitting into two integrals. -/
theorem rubi1224r45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule45_nondegenerate.conditions
      listRule45_nondegenerate.body
        listRule45_nondegenerate.result
      listRule45_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule45_nondegenerate, listRule45, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, hl1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem listRule45_nondegenerate_fractional_real : listRule45_nondegenerate.HoldsF .real
  :=
  rubi1224r45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real S1_2.section1StatedVariantProofsH_real_ord

theorem listRule45_nondegenerate_fractional_complex : listRule45_nondegenerate.HoldsF
  .complex :=
  rubi1224r45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    S1_2.section1StatedVariantProofsH_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi1224r46` with the condition `c d^2 + a e^2 ≠ 0`. -/
def listRule46_nondegenerate : CRule :=
  { listRule46 with
    id := listRule46.id ++ "_nondegenerate"
    conditions := listRule46.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #46: splitting into two integrals. -/
theorem rubi1224r46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule46_nondegenerate.conditions
      listRule46_nondegenerate.body
        listRule46_nondegenerate.result
      listRule46_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule46_nondegenerate, listRule46, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem listRule46_nondegenerate_fractional_real : listRule46_nondegenerate.HoldsF .real
  :=
  rubi1224r46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real S1_2.section1StatedVariantProofsH_real_ord

theorem listRule46_nondegenerate_fractional_complex : listRule46_nondegenerate.HoldsF
  .complex :=
  rubi1224r46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    S1_2.section1StatedVariantProofsH_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi1224r48` with the condition `c d^2 + a e^2 ≠ 0`. -/
def listRule48_nondegenerate : CRule :=
  { listRule48 with
    id := listRule48.id ++ "_nondegenerate"
    conditions := listRule48.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #48: splitting into two integrals. -/
theorem rubi1224r48Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule48_nondegenerate.conditions
      listRule48_nondegenerate.body
        listRule48_nondegenerate.result
      listRule48_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule48_nondegenerate, listRule48, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, hl1, hl2, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem listRule48_nondegenerate_fractional_real : listRule48_nondegenerate.HoldsF .real
  :=
  rubi1224r48Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2.section1StatedVariantProofsH_real_ord

theorem listRule48_nondegenerate_fractional_complex : listRule48_nondegenerate.HoldsF
  .complex :=
  rubi1224r48Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2.section1StatedVariantProofsH_complex_ord

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: the quartic factors as `(d + e x^2) (a / d + c x^2 / e)`. -/
theorem rubi1224r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule11_nondegenerate.conditions
      listRule11_nondegenerate.body
      listRule11_nondegenerate.result listRule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule11_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hd, he⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  obtain ⟨n, hp⟩ := hp
  obtain rfl := (I.toInt?_eq _ _).1 hp
  have hfac : ∀ x : 𝕜, a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) :=
    by
    intro x
    field_simp
    linear_combination (-x ^ 2) * h0
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x ^ 2) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem listRule11_nondegenerate_fractional_real : listRule11_nondegenerate.HoldsF .real :=
  rubi1224r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule11_nondegenerate_fractional_complex : listRule11_nondegenerate.HoldsF .complex :=
  rubi1224r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #12: the quartic factors as `(d + e x^2) (a / d + c x^2 / e)`. -/
theorem rubi1224r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule12_nondegenerate.conditions
      listRule12_nondegenerate.body
      listRule12_nondegenerate.result listRule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule12_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p"
    = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨h0, hp, hd, he⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  obtain ⟨n, hp⟩ := hp
  obtain rfl := (I.toInt?_eq _ _).1 hp
  have hfac : ∀ x : 𝕜, a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    intro x
    field_simp
    linear_combination (-x ^ 2) * h0
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x ^ 2) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem listRule12_nondegenerate_fractional_real : listRule12_nondegenerate.HoldsF .real :=
  rubi1224r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule12_nondegenerate_fractional_complex : listRule12_nondegenerate.HoldsF .complex :=
  rubi1224r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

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

/-- 1.2.2.4 #47 fails over `ℝ` at `a = 0` and `c = 0` and `e = 0`, `m = 2`, `q = -7 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem listRule47_fractional_counterexample_real : ¬listRule47.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule47 h (by simp [listRule47, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 2
      else if s = "q" then -7 / 2 else 1)
    (by real_defined [listRule47, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule47, h0, h0.ne', pow_pos h0 2, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats])
  real_defined [listRule47, Toolkit.section1_4StatedCounterexamplesMore_halves, Toolkit.section1_4StatedCounterexamplesMore_rats] at hΦ

end

end OSR.Rubi.S1_2_2_4
