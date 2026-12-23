module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.C1.S1_2_3_1.Stated
public import OSR.Rubi.C1.S1_2_3_6.Stated
public import OSR.Rubi.C1.S1_3_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.HalfPower
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSplit
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_1

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_2_3_1_r5 with NeQ[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_1_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9115
  description := "rubi_1_2_3_1_r5 with NeQ[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p.m#5"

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem trinomNegPow_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule1.conditions listRule1.body listRule1.result
      listRule1.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [listRule1])
  have heq := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [listRule1])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hn2 : env "n2" = 2 * env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  have hneg : n < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have k1 : I.toInt? (2 * env "n" * env "p") = some (2 * n * p) := T _ _ (by rw [hn, hp]; push_cast; ring)
  have k2 : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  have k3 : I.toInt? (-(2 * env "n")) = some (-(2 * n)) := T _ _ (by rw [hn]; push_cast; ring)
  have k4 : I.toInt? (2 * env "n") = some (2 * n) := T _ _ (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule1.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n + env "c" * w ^ (2 * n) ≠ 0) := by
    intro w h
    simp [listRule1, Defined, eval, hkn, hkp, hn2, k4] at h
    exact ⟨h.1.1 hneg, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, k1, k2, k3, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw0
    rw [show w ^ (2 * n) = w ^ n * w ^ n by rw [two_mul, zpow_add₀ hw0]] at h0 ⊢
    field_simp at h0
    linear_combination h0
  · exact Eventually.of_forall fun _ => by simp [listRule1, Defined]
  · simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule1.integrals.map (·.1)) Φ "x" w)
        listRule1.result) = Φ "I1" := by
      funext w
      simp [listRule1, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [listRule1, eval, k1, k2, k3, k4, hkn, hkp, hn2]
    simpa [zpow_neg] using Toolkit.trinom_core t (env "a") (env "b") (env "c") n p ht0

theorem listRule1_real : listRule1.Holds .real :=
  trinomNegPow_holds Interp.real Interp.real_lt_rat

theorem listRule1_complex : listRule1.Holds .complex :=
  trinomNegPow_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.1 #5** with `a n (p + 1) (b² - 4 a c) ≠ 0` and `p < -1`: the reduction of
`(a + b xⁿ + c x²ⁿ)^p`. -/
theorem rubi1231r5Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  intro env hc t hF
  have hW : env "a" * env "n" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.int (-1)) (.var "p")) (by simp [rule5_nondegenerate])
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hkn, hkp] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : I.lt ((q : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e1' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule5_nondegenerate.body →
      ((j < 0 → ¬w = 0) ∧ (2 * j < 0 → ¬w = 0)) ∧ (q < 0 → ¬(env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) = 0) := by
    intro w h
    simpa [rule5_nondegenerate, Defined, eval, hkn, hkp, e1, Toolkit.toInt_two] using h
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hD w hw
    simp [Defined, eval, hkn, e1', e2, Toolkit.toInt_two]
    first | exact ⟨⟨h1, h2⟩, fun h => h3 (by omega)⟩ | exact ⟨h1, ⟨h1, h2⟩, fun h => h3 (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hD w hw
    simp [rule5_nondegenerate, Defined, eval, recEnv, hkn, e1', e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨⟨h1, ⟨h1, h2⟩, fun h => h3 (by omega)⟩, hW'.1, by simpa using hW'.2⟩
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hj1, hj2⟩, hA⟩ := hD t hF.self_of_nhds
    have hA0 : (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ≠ 0 := hA (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "n" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") + env "b" * env "c" * (env "n" * (2 * env "p" + 3) + 1) * t ^ j) * (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkn, e1', e2, Toolkit.toInt_two]
      try ring
    have hEF : eval I (Function.update env "x" t) rule5_nondegenerate.body = (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ^ q := by
      simp [rule5_nondegenerate, eval, hkn, hkp, e1, Toolkit.toInt_two]
    set u := (env "a" * env "n" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu_def
    have hU : env "a" * env "n" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule5_nondegenerate.integrals.map (·.1)) Φ "x" w) rule5_nondegenerate.result) =
        fun w => -1 * w * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * w ^ j) * (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ^ (q + 1) * u + u * Φ "I1" w := by
      funext w
      simp [rule5_nondegenerate, eval, recEnv, hkn, e1', e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hj1 h)
      · exact Or.inr (by omega)
    have hx2 : t ≠ 0 ∨ 0 ≤ 2 * j := by
      by_cases h : 2 * j < 0
      · exact Or.inl (hj2 h)
      · exact Or.inr (by omega)
    have k1 : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (hj1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have k2 : ((2 * j : ℤ) : 𝕜) * t ^ (2 * j - 1) * t = ((2 * j : ℤ) : 𝕜) * t ^ (2 * j) := by
      rcases em (2 * j = 0) with h0 | h0
      · rw [h0]; simp
      · have h' : t ≠ 0 ∨ 0 ≤ 2 * j - 1 := by
          by_cases h : 2 * j < 0
          · exact Or.inl (hj2 h)
          · exact Or.inr (by omega)
        rw [show t ^ (2 * j) = t ^ (2 * j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hT := hasDerivAt_zpow j t hx
    have hT2 := hasDerivAt_zpow (2 * j) t hx2
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j))) (env "b" * ((j : 𝕜) * t ^ (j - 1)) + env "c" * (((2 * j : ℤ) : 𝕜) * t ^ (2 * j - 1))) t :=
      ((hT.const_mul (env "b")).const_add (env "a")).add (hT2.const_mul (env "c"))
    have hN : HasDerivAt (fun w => -1 * w * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * w ^ j))
        (-1 * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * t ^ j) + -1 * t * (env "b" * env "c" * ((j : 𝕜) * t ^ (j - 1)))) t := by
      have := ((hasDerivAt_id' t).const_mul (-1)).mul ((hT.const_mul (env "b" * env "c")).const_add (env "b" ^ 2 + -1 * 2 * env "a" * env "c"))
      convert this using 1 <;> first | ring1 | (funext w; simp only [id]) | (funext w; ring1)
    have hAp := (hasDerivAt_zpow (q + 1) _ (Or.inl hA0)).comp t hAd
    refine (((hN.mul hAp).mul_const u).add (hΦ'.const_mul u)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hA0)]
    rw [show t ^ (2 * j) = (t ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast] at k2 ⊢
    generalize (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ q = Y
    generalize t ^ (j - 1) = R1 at k1 ⊢
    generalize t ^ (2 * j - 1) = R2 at k2 ⊢
    generalize t ^ j = T at k1 k2 ⊢
    clear_value u
    simp only [h_n, h_p] at hU ⊢
    push_cast at k2 ⊢
    linear_combination Y * hU +
      (u * Y * (-(env "b" * env "c" * (env "a" + env "b" * T + env "c" * T ^ 2)) - ((q : 𝕜) + 1) * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * T) * env "b")) * k1 +
      (u * Y * (-((q : 𝕜) + 1) * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * T) * env "c")) * k2

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real :=
  rubi1231r5Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex :=
  rubi1231r5Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

omit [CharZero 𝕜] in
/-- 1.2.3.1 #5: raising the exponent of the trinomial. -/
theorem rubi1231r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, hk, hD⟩ := hcs
  obtain ⟨⟨ha, hn⟩, hp⟩ := id hk
  obtain ⟨⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, fun Φ h1 => ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨hk, hD⟩⟩, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).mul (((K.hasDerivAt_var hN0).const_mul
    _).const_add _)).mul (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
      hTi.self_of_nhds)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : b ^ 2 + -(4 * a * c) = s at *
  field_simp
  subst hz hr
  ring

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi1231r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi1231r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n2" (by decide) hd; ⟨hv, .inv_two K hv (.pow
    (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.app2 _ (.var rfl)
    (.inv_pow_two R (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))⟩

theorem rule3_fractional_real : CRule.HoldsF rule3 .real :=
  rule3_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule3_fractional_complex : CRule.HoldsF rule3 .complex :=
  rule3_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_affine K "u0" "u1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .linear_self
    (.var rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .linear_self (.of_eq (hc _
    (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp [evalF, show
    rule9.x = "x" from rfl])) (by decide)))) (.var rfl) (by decide)

theorem rule9_fractional_real : CRule.HoldsF rule9 .real :=
  rule9_substF PowerCalc.real PowerAlg.real

theorem rule9_fractional_complex : CRule.HoldsF rule9 .complex :=
  rule9_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_3_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_3_1.rule1_complex : OSR.Rubi.S1_2_3_1.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_1.listRule1) rfl []
    (by simp [OSR.Rubi.S1_2_3_1.rule1, OSR.Rubi.S1_2_3_1.listRule1]) (by simp)
    OSR.Rubi.S1_2_3_1.listRule1_complex

theorem OSR.Rubi.S1_2_3_1.rule1_real : OSR.Rubi.S1_2_3_1.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_1.listRule1) rfl []
    (by simp [OSR.Rubi.S1_2_3_1.rule1, OSR.Rubi.S1_2_3_1.listRule1]) (by simp)
    OSR.Rubi.S1_2_3_1.listRule1_real

theorem OSR.Rubi.S1_2_3_1.rule5_complex : OSR.Rubi.S1_2_3_1.rule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_1.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_1.rule5, OSR.Rubi.S1_2_3_1.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h2 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_1.rule5_nondegenerate_complex

theorem OSR.Rubi.S1_2_3_1.rule5_fractional_complex : OSR.Rubi.S1_2_3_1.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_1.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_1.rule5, OSR.Rubi.S1_2_3_1.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h2 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_1.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_1.rule5_fractional_real : OSR.Rubi.S1_2_3_1.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_1.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_1.rule5, OSR.Rubi.S1_2_3_1.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h2 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_1.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_1.rule5_real : OSR.Rubi.S1_2_3_1.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_1.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_1.rule5, OSR.Rubi.S1_2_3_1.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h2 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_1.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_1.rule5_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  exact ⟨⟨⟨H6, H7⟩, H8⟩, rfl⟩

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_linear Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_linear Laws.complex

theorem rule10_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H5) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ k1)⁻¹) (-k1) 0 H5 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H7 ⊢
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H5)
  have hn1 : P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c) * (1 / P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), h, zero_mul])
  have hp4 := L.int_pow (v := a + b * P.pow x (-1 * n) + c * (P.pow x (-1
      * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n) * a + c) ^ k1
      * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
          * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = ((P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c)) / (P.pow x (-1
        * n) ^ 2) by (generalize P.pow x (-1 * n) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H5))
  have hz2 : P.pow x (-1 * n) ^ (-(2 * k1)) = ((P.pow x (-1
      * n) ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow_ne H5) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1
      * n) ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c) ^ k1 * ((P.pow x (-1 * n) ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = (P.pow x (-1
          * n) ^ 2 * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-2 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp5.1⟩, hp3.1, inv_ne_zero ((zpow_ne_zero k1 (L.pow_ne H5)))⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H5))
  generalize P.pow x (-1 * n) = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * b + X1 * a + c) ^ k1 = X3 at *
  field_simp

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_linear Laws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_linear Laws.complex

theorem listRule8_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule8.conditions listRule8.body listRule8.result listRule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H5) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ k1)⁻¹) (-k1) 0 H5 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H7 ⊢
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H5)
  have hn1 : P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c) * (1 / P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), h, zero_mul])
  have hp4 := L.int_pow (v := a + b * P.pow x (-1 * n) + c * (P.pow x (-1
      * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n) * a + c) ^ k1
      * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
          * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = ((P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c)) / (P.pow x (-1
        * n) ^ 2) by (generalize P.pow x (-1 * n) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H5))
  have hz2 : P.pow x (-1 * n) ^ (-(2 * k1)) = ((P.pow x (-1
      * n) ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow_ne H5) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1
      * n) ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c) ^ k1 * ((P.pow x (-1 * n) ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = (P.pow x (-1
          * n) ^ 2 * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-2 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp5.1⟩, hp3.1, inv_ne_zero ((zpow_ne_zero k1 (L.pow_ne H5)))⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H5))
  generalize P.pow x (-1 * n) = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * b + X1 * a + c) ^ k1 = X3 at *
  field_simp

theorem listRule8_fractional_real : listRule8.HoldsF .real := listRule8_linear Laws.real

theorem listRule8_fractional_complex : listRule8.HoldsF .complex := listRule8_linear Laws.complex

/-- RUBI 1.2.3.1 #12, with b^2 - 4 a c ≥ 0. -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_1_r12_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202690
  description := "RUBI 1.2.3.1 #12"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p.m#12"

theorem rule7_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, Hg1⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H8 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2)
        * (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2) * (2
        * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  refine ⟨⟨⟨⟨(L.root_of_nonneg _ Hg1), H6⟩, hn4⟩, ⟨(L.root_of_nonneg _ Hg1), H6⟩, hn6⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩,
      (L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow x n = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * X1 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real := rule7_nondegenerate_linear Laws.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex := rule7_nondegenerate_linear Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn, ⟨⟨hc0, h1⟩, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.half_exponent H hx hn
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c * ((q + -1 * r * X + X ^ 2) * (q + r * X + X ^ 2)) := by
    linear_combination -e3 + X ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * c * q * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hq0) hr0
  have hk' : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk hk'
  generalize e1 : q + -1 * r * X + X ^ 2 = D1 at *
  generalize e2 : q + r * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_linear Laws.real
    root_of_not_int_real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_linear Laws.complex
    root_of_not_int_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, Ho1, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1) = (P.pow x n ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow_ne H5) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n * (k1 : 𝕜)) (r := (P.pow x n ^ k1) ^ 2) (2 * k1) 0 H5 rfl
      (by push_cast; ring) (by rw [hz1] <;> simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H7 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7)
      (by linear_combination h)
  have hp5 := L.int_pow (v := a + b * P.pow x n + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n * b + a) by
          ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hn2 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n * b +
        a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H5))
  have hz2 : P.pow x n ^ (-(2 * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H5) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.int_pow (v := c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ =
          (P.pow x n ^ 2 * c + P.pow x n * b + a) * P.pow x n ^ (-2 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨hp2.1, ⟨hp3.1, hp4.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H5))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * c + X1 * b + a) ^ k1 = X3 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_reduction Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_reduction Laws.complex

theorem listRule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule1.conditions listRule1.body listRule1.result
        listRule1.integrals := by
  refine L.reduction (derivative% listRule1) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, Ho1, k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1) = (P.pow x n ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow_ne H1) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n * (k1 : 𝕜)) (r := (P.pow x n ^ k1) ^ 2) (2 * k1) 0 H1 rfl
      (by push_cast; ring) (by rw [hz1] <;> simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H3 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H3)
      (by linear_combination h)
  have hp5 := L.int_pow (v := a + b * P.pow x n + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H3)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n * b + a) by
          ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn2 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n * b +
        a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H1))
  have hz2 : P.pow x n ^ (-(2 * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H1) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.int_pow (v := c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ =
          (P.pow x n ^ 2 * c + P.pow x n * b + a) * P.pow x n ^ (-2 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨hp2.1, ⟨hp3.1, hp4.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H1))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * c + X1 * b + a) ^ k1 = X3 at *
  field_simp

theorem listRule1_fractional_real : listRule1.HoldsF .real := listRule1_reduction Laws.real

theorem listRule1_fractional_complex : listRule1.HoldsF .complex := listRule1_reduction Laws.complex

end

end OSR.Rubi.S1_2_3_1
