module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.IntegrationRec47
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = -1, d = -1, m = -1, p = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1212r104_counterexample_real and rubi1212r104_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule104_counterexample_real : ¬ listRule104.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule104.conditions listRule104.body listRule104.result listRule104.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then -1 else 0) (1 : ℝ) (by simp [listRule104, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [listRule104, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (fun h w => w * (((listRule104.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then -1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule104, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule104, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, recEnv] at h <;> norm_num at h

/-- counterexample: at c = -1, d = -1, m = -1, p = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1212r104_counterexample_real and rubi1212r104_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule104_counterexample_complex : ¬ listRule104.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule104.conditions listRule104.body listRule104.result listRule104.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then -1 else 0) (1 : ℂ) (by simp [listRule104, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [listRule104, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (fun h w => w * (((listRule104.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" ∨ s = "d" ∨ s = "m" ∨ s = "p" then -1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule104, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule104, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.2 #104 with a non-degeneracy condition -/
def listRule104_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r104_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)]
  priority := 73104
  description := "RUBI 1.2.1.2 #104 with a non-degeneracy condition"
  provenance := Helpers.integrationRec47_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:104" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#104"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #104** with `(m + 1) (c d² + a e²) ≠ 0`. -/
theorem rubi1212r104Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule104_nondegenerate.conditions listRule104_nondegenerate.body listRule104_nondegenerate.result listRule104_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [listRule104_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec47_toInt?_two] using h
  have h2 : env "m" + 2 * env "p" + 3 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [listRule104_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hP : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) ≠ 0 := right_ne_zero_of_mul hW
  have h2P : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) ≠ 0 := hP
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule104_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule104_nondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule104_nondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule104_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec47_toInt?_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule104_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [Defined, eval, hkm1, hkp, Toolkit.integrationRec47_toInt?_two]
    exact ⟨fun h => h1 (by omega), h2⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [listRule104_nondegenerate, Defined, eval, recEnv, hkm1, hkp1, Toolkit.integrationRec47_toInt?_neg_one, Toolkit.integrationRec47_toInt?_two]
    exact ⟨⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, left_ne_zero_of_mul hW, hP⟩, hP⟩
  · simp only [listRule104_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule104_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule104_nondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "c" * w ^ 2) ^ (q + 1) * ((env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹ +
          (env "c" * env "d") * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule104_nondegenerate, eval, recEnv, hkm1, hkp1, Toolkit.integrationRec47_toInt?_neg_one, Toolkit.integrationRec47_toInt?_two]
    rw [hfun]
    have hA : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).pow 2).const_mul (env "c")).const_add (env "a")
    have hEF : eval I (Function.update env "x" t) listRule104_nondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [listRule104_nondegenerate, eval, hkm, hkp, Toolkit.integrationRec47_toInt?_two]
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * (env "a" + env "c" * t ^ 2) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkm1, hkp, Toolkit.integrationRec47_toInt?_two]
    rw [hEF]
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).const_mul (env "e")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).add
          (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.integrationRec47_zpow_succ_of _ _ hA0, Toolkit.integrationRec47_zpow_succ_of _ _ hB0]
    generalize (env "d" + env "e" * t) ^ k = X
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    simp only [hm, hp] at h2 hW ⊢
    push_cast at hW ⊢
    set u := (((k : 𝕜) + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹ with hu_def
    have hu : ((k : 𝕜) + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    set v := (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ with hv_def
    have hv : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * v = 1 := by rw [hv_def]; exact mul_inv_cancel₀ h2P
    have huv : 2 * ((q : 𝕜) + 1) * u + v = 0 := by
      have h0 : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * (2 * ((q : 𝕜) + 1) * u + v) = 0 := by
        linear_combination ((env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * u) * h2 - hu + hv
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h h2P
      · exact h
    linear_combination (X * Y) * hu + (X * Y * env "c" * u * (env "e" * t - env "d") * (env "d" + env "e" * t)) * h2 + (X * Y * env "c" * env "d" * (env "d" + env "e" * t)) * huv

theorem listRule104_nondegenerate_real : listRule104_nondegenerate.Holds .real :=
  rubi1212r104Nondeg_holds Interp.real

theorem listRule104_nondegenerate_complex : listRule104_nondegenerate.Holds .complex :=
  rubi1212r104Nondeg_holds Interp.complex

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

/-- 1.2.1.2 #126 fails over `ℝ` at `a = 0`, `m = -3`, `p = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem listRule126_fractional_counterexample_real :
    ¬listRule126.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesG_rec_integral_defined listRule126 h
    (fun s => if s = "a" then 0 else if s = "m" then -3 else if s = "p" then 5 / 2 else 1)
    (by real_defined [listRule126, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule126, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats])
  real_defined [listRule126, substAtF, List.lookup, S1.section1StatedCounterexamplesG_root_one, S1.section1StatedCounterexamplesG_halves, S1.section1StatedCounterexamplesG_rats]
    at hΦ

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

/-- 1.2.1.2 #119 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem listRule119_fractional_counterexample_real :
    ¬listRule119.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesH_rec_integral_defined listRule119 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [listRule119, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule119, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
        S1.thirds, S1.defs_more, S1.more_vals])
  real_defined [listRule119, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

/-- 1.2.1.2 #120 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem listRule120_fractional_counterexample_real :
    ¬listRule120.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesH_rec_integral_defined listRule120 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [listRule120, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule120, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
        S1.thirds, S1.defs_more, S1.more_vals])
  real_defined [listRule120, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #104: the case `b = 0` of #103. -/
theorem rubi1212r104Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule104_nondegenerate.conditions
      listRule104_nondegenerate.body
      listRule104_nondegenerate.result
        listRule104_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule104_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h2, hm, h1, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul
      (e * ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (c * d * (c * d ^ 2 + a * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + 1) * (c * d ^ 2 + a * e ^ 2)) (mul_ne_zero h1 h2)
  generalize ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := c * d ^ 2 + a * e ^ 2) (h2)
  generalize (c * d ^ 2 + a * e ^ 2)⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hk1 hDi hQi 
  grind

theorem listRule104_nondegenerate_fractional_real : listRule104_nondegenerate.HoldsF .real :=
  rubi1212r104Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule104_nondegenerate_fractional_complex : listRule104_nondegenerate.HoldsF .complex
  :=
  rubi1212r104Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_1_2
