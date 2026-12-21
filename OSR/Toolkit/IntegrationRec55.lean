module

public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rule
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec55_toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec55_zpow_succ_of (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

theorem integrationRec55_toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec55_toInt?_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

/-- **1.1.1.3 #12** with `p > 0`: `(b e - a f) (c + d x) - (d e - c f) (a + b x) = (b c - a d) (e + f x)`. -/
theorem rubi1113r12Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rubi1113r12Nondeg.conditions rubi1113r12Nondeg.body rubi1113r12Nondeg.result rubi1113r12Nondeg.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi1113r12Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi1113r12Nondeg])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi1113r12Nondeg, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi1113r12Nondeg.body →
      (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi1113r12Nondeg, Defined, eval, hkp, integrationRec55_toInt?_neg_one] at h
    refine ⟨?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi1113r12Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, integrationRec55_toInt?_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, integrationRec55_toInt?_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi1113r12Nondeg, Defined, eval, recEnv, integrationRec55_toInt?_neg_one]
      first | done | exact hW | tauto | simp_all
  · simp only [rubi1113r12Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, e3, e4, e5, integrationRec55_toInt?_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ (k - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e3, e4, e5, integrationRec55_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi1113r12Nondeg.body =
        (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [rubi1113r12Nondeg, eval, hkp, integrationRec55_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (rubi1113r12Nondeg.integrals.map (·.1)) Φ "x" w) rubi1113r12Nondeg.result) =
        fun w => (env "b" * env "e" + -1 * env "a" * env "f") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w + (-1 * (env "d" * env "e" + -1 * env "c" * env "f")) * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi1113r12Nondeg, eval, recEnv, integrationRec55_toInt?_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYE : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← integrationRec55_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYE, mul_inv]
    have hU : (env "a" + env "b" * t) * (env "a" + env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.1
    have hV : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "e" + env "f" * t) ^ (k - 1) = Y
    generalize (env "a" + env "b" * t)⁻¹ = U at hU ⊢
    generalize (env "c" + env "d" * t)⁻¹ = V at hV ⊢
    generalize (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = u at hu ⊢
    linear_combination (Y * U * V * (env "e" + env "f" * t)) * hu - (Y * (env "b" * env "e" + -1 * env "a" * env "f") * u * U) * hV +
      (Y * (env "d" * env "e" + -1 * env "c" * env "f") * u * V) * hU

theorem rubi1113r12Nondeg_real : rubi1113r12Nondeg.Holds .real :=
  rubi1113r12Nondeg_holds Interp.real Interp.real_lt_rat

theorem rubi1113r12Nondeg_complex : rubi1113r12Nondeg.Holds .complex :=
  rubi1113r12Nondeg_holds Interp.complex Interp.complex_lt_rat

/-- **1.1.1.4 #38** with `p > 0`: `(b e - a f) (c + d x) - (d e - c f) (a + b x) = (b c - a d) (e + f x)`. -/
theorem rubi1114r38Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rubi1114r38Nondeg.conditions rubi1114r38Nondeg.body rubi1114r38Nondeg.result rubi1114r38Nondeg.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi1114r38Nondeg])
    simpa [Cond.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi1114r38Nondeg])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi1114r38Nondeg, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | qg
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi1114r38Nondeg, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi1114r38Nondeg.body →
      (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ (qg < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [rubi1114r38Nondeg, Defined, eval, hkp, hkq, integrationRec55_toInt?_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi1114r38Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0, hG0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, hkq, integrationRec55_toInt?_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0, hG0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, hkq, integrationRec55_toInt?_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi1114r38Nondeg, Defined, eval, recEnv, integrationRec55_toInt?_neg_one]
      first | done | exact hW | tauto | simp_all
  · simp only [rubi1114r38Nondeg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "g" + env "h" * t) ^ qg * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, e3, e4, e5, hkq, integrationRec55_toInt?_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ (k - 1) * (env "g" + env "h" * t) ^ qg * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e3, e4, e5, hkq, integrationRec55_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi1114r38Nondeg.body =
        (env "e" + env "f" * t) ^ k * (env "g" + env "h" * t) ^ qg * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [rubi1114r38Nondeg, eval, hkp, hkq, integrationRec55_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (rubi1114r38Nondeg.integrals.map (·.1)) Φ "x" w) rubi1114r38Nondeg.result) =
        fun w => (env "b" * env "e" + -1 * env "a" * env "f") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w + (-1 * (env "d" * env "e" + -1 * env "c" * env "f")) * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi1114r38Nondeg, eval, recEnv, integrationRec55_toInt?_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYE : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← integrationRec55_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYE, mul_inv]
    have hU : (env "a" + env "b" * t) * (env "a" + env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.1
    have hV : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.2.1
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "e" + env "f" * t) ^ (k - 1) = Y
    generalize (env "g" + env "h" * t) ^ qg = Z
    generalize (env "a" + env "b" * t)⁻¹ = U at hU ⊢
    generalize (env "c" + env "d" * t)⁻¹ = V at hV ⊢
    generalize (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = u at hu ⊢
    linear_combination ((Y * Z) * U * V * (env "e" + env "f" * t)) * hu - ((Y * Z) * (env "b" * env "e" + -1 * env "a" * env "f") * u * U) * hV +
      ((Y * Z) * (env "d" * env "e" + -1 * env "c" * env "f") * u * V) * hU

theorem rubi1114r38Nondeg_real : rubi1114r38Nondeg.Holds .real :=
  rubi1114r38Nondeg_holds Interp.real Interp.real_lt_rat

theorem rubi1114r38Nondeg_complex : rubi1114r38Nondeg.Holds .complex :=
  rubi1114r38Nondeg_holds Interp.complex Interp.complex_lt_rat

end

end OSR.Toolkit
