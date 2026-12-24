module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_1_2_9.Proofs1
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
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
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
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.IntegrationNum1.Helpers (migrated)

end

section

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

end

section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section

open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.IntegrationNum1.Helpers (migrated)

end

section

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one

end

section

open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_five
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.4 #65 when c e (m + 2 p + 3) ≠ 0 -/
def listRule65_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r65_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:65"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0)]
  priority := 7180
  description := "RUBI 1.2.1.4 #65 when c e (m + 2 p + 3) ≠ 0"
  provenance := Toolkit.Helpers.integrationRec42_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:65" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#65"

/-- RUBI 1.2.1.4 #66 when c e (m + 2 p + 3) ≠ 0 -/
def listRule66_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r66_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:66"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int (-1))))
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0),
    .eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0)]
  priority := 7190
  description := "RUBI 1.2.1.4 #66 when c e (m + 2 p + 3) ≠ 0"
  provenance := Toolkit.Helpers.integrationRec42_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:66" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#66"

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.4 #65** with `c e (m + 2 p + 3) ≠ 0`. -/
theorem rubi1214r65Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule65_nondegenerate.conditions listRule65_nondegenerate.body listRule65_nondegenerate.result := by
  intro env hc t hF
  have hW : env "c" * env "e" * (env "m" + 2 * env "p" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0)) (by simp [listRule65_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [listRule65_nondegenerate])
  have h2 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [listRule65_nondegenerate])
  replace h1 : env "b" * env "e" * (env "m" + env "p" + 2) + 2 * env "c" * env "d" * (env "p" + 1) = 0 := by simpa [Cond.Holds, Defined, eval] using h1
  replace h2 : env "b" * env "d" * (env "p" + 1) + env "a" * env "e" * (env "m" + 1) = 0 := by simpa [Cond.Holds, Defined, eval] using h2
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule65_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule65_nondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule65_nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [listRule65_nondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → env "d" + env "e" * w ≠ 0) → (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) →
      Defined I (Function.update env "x" w) listRule65_nondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [listRule65_nondegenerate, Defined, eval, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, hW'.1, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) listRule65_nondegenerate.result =
        (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) *
          (env "c" * env "e" * (env "m" + 2 * env "p" + 3))⁻¹ := by
      intro w
      simp [listRule65_nondegenerate, eval, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) listRule65_nondegenerate.body =
        t ^ 2 * (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [listRule65_nondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) listRule65_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) *
          (env "c" * env "e" * (env "m" + 2 * env "p" + 3))⁻¹ from funext hE]
    have hA : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hA0 : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "d" + env "e" * t) ^ k = X
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    simp only [hm, hp] at h1 h2 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (X * Y) * (t * h1 + h2)

theorem listRule65_nondegenerate_real : listRule65_nondegenerate.Holds .real :=
  rubi1214r65Nondeg_holds Interp.real

theorem listRule65_nondegenerate_complex : listRule65_nondegenerate.Holds .complex :=
  rubi1214r65Nondeg_holds Interp.complex

/-- **1.2.1.4 #66** with `c e (m + 2 p + 3) ≠ 0`. -/
theorem rubi1214r66Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule66_nondegenerate.conditions listRule66_nondegenerate.body listRule66_nondegenerate.result := by
  intro env hc t hF
  have hW : env "c" * env "e" * (env "m" + 2 * env "p" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0)) (by simp [listRule66_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 := hc (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [listRule66_nondegenerate])
  have h2 := hc (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [listRule66_nondegenerate])
  replace h1 : env "d" * (env "p" + 1) = 0 := by simpa [Cond.Holds, Defined, eval] using h1
  replace h2 : env "a" * (env "m" + 1) = 0 := by simpa [Cond.Holds, Defined, eval] using h2
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule66_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule66_nondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule66_nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ (q < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [listRule66_nondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → env "d" + env "e" * w ≠ 0) → (q < 0 → env "a" + env "c" * w ^ 2 ≠ 0) →
      Defined I (Function.update env "x" w) listRule66_nondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [listRule66_nondegenerate, Defined, eval, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, hW'.1, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) listRule66_nondegenerate.result =
        (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "c" * w ^ 2) ^ (q + 1) *
          (env "c" * env "e" * (env "m" + 2 * env "p" + 3))⁻¹ := by
      intro w
      simp [listRule66_nondegenerate, eval, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) listRule66_nondegenerate.body =
        t ^ 2 * (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [listRule66_nondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) listRule66_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "c" * w ^ 2) ^ (q + 1) *
          (env "c" * env "e" * (env "m" + 2 * env "p" + 3))⁻¹ from funext hE]
    have hA : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hA0 : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k := by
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
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "d" + env "e" * t) ^ k = X
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    simp only [hm, hp] at h1 h2 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (X * Y) * (env "e" * h2 + 2 * env "c" * t * h1)

theorem listRule66_nondegenerate_real : listRule66_nondegenerate.Holds .real :=
  rubi1214r66Nondeg_holds Interp.real

theorem listRule66_nondegenerate_complex : listRule66_nondegenerate.Holds .complex :=
  rubi1214r66Nondeg_holds Interp.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp]
   _root_.OSR.Rubi.S1_2_1_4List.listRule1 _root_.OSR.Rubi.S1_2_1_4List.listRule65
  _root_.OSR.Rubi.S1_2_1_4List.listRule66 _root_.OSR.Rubi.S1_2_1_4List.listRule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #65: the integral of `x^2 (d + e x)^m (a + b x + c x^2)^p` has one term. -/
theorem rubi1214r65Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule65_nondegenerate.conditions
      listRule65_nondegenerate.body
      listRule65_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule65_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hs0⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hs0⟩⟩, ?_⟩
  refine (((K.hasDerivAt_affine hLi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_quadratic K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : (m + 1) * e * (a + b * t + c * t ^ 2) + (p + 1) * (b + c * (2 * t)) * (d + e * t) =
      c * e * (m + 2 * p + 3) * t ^ 2 := by
    linear_combination h2 + t * h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + b * t + c * t ^ 2) p = U
  trans X * U * ((m + 1) * e * (a + b * t + c * t ^ 2) + (p + 1) * (b + c * (2 * t)) * (d + e * t))
    /
      (c * e * (m + 2 * p + 3))
  · generalize a + b * t + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp

theorem listRule65_nondegenerate_fractional_real : listRule65_nondegenerate.HoldsF .real :=
  rubi1214r65Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule65_nondegenerate_fractional_complex : listRule65_nondegenerate.HoldsF .complex :=
  rubi1214r65Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #66: the same for `a + c x^2`. -/
theorem rubi1214r66Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule66_nondegenerate.conditions
      listRule66_nondegenerate.body
      listRule66_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule66_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hs0⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hs0⟩⟩, ?_⟩
  refine (((K.hasDerivAt_affine hLi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : (m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t) =
      c * e * (m + 2 * p + 3) * t ^ 2 := by
    linear_combination e * mul_eq_zero.2 h2 + 2 * c * t * mul_eq_zero.2 h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + c * t ^ 2) p = U
  trans X * U * ((m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t)) /
      (c * e * (m + 2 * p + 3))
  · generalize a + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp

theorem listRule66_nondegenerate_fractional_real : listRule66_nondegenerate.HoldsF .real :=
  rubi1214r66Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule66_nondegenerate_fractional_complex : listRule66_nondegenerate.HoldsF .complex :=
  rubi1214r66Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem mul_pow_r {u v m : ℝ} (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, m = k)
    (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (0 < u * v ∨ u * v ≠ 0 ∧ ∃ k : ℤ, m = k) ∧
    PowerExt.real.pow (u * v) m = PowerExt.real.pow u m * PowerExt.real.pow v m := by
  change _ ∧ (u * v) ^ m = u ^ m * v ^ m
  have hz : ∀ k : ℤ, m = k → (u * v) ^ m = u ^ m * v ^ m := by
    rintro k rfl
    simp only [Real.rpow_intCast, mul_zpow]
  rcases hu with hu | ⟨hu, k, hk⟩
  · rcases hv with hv | ⟨hv, k, hk⟩
    · exact ⟨Or.inl (mul_pos hu hv), Real.mul_rpow hu.le hv.le⟩
    · exact ⟨Or.inr ⟨mul_ne_zero hu.ne' hv, k, hk⟩, hz k hk⟩
  · exact ⟨Or.inr ⟨mul_ne_zero hu (hv.elim (fun h => h.ne') fun h => h.1), k, hk⟩, hz k hk⟩

/-- 1.2.1.4 #51: the two linear factors multiply to `d f + e g x²`. -/
theorem listRule51_fractional_real : listRule51.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule51.conditions
    listRule51.body listRule51.result
      listRule51.integrals
  intro env hcs t hF
  simp [listRule51, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hE, -, -⟩ := hcs
  obtain rfl : m = n := by linarith
  have he : ∀ x : ℝ, d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by
    intro x
    linear_combination -x * hE
  refine ⟨⟨?_, h3⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h1, h2] with x h h'
    rw [he]
    exact (mul_pow_r h h').1
  rw [he, (mul_pow_r h1.self_of_nhds h2.self_of_nhds).2]

/-- 1.2.1.4 #52: the two linear factors multiply to `d f + e g x²`. -/
theorem listRule52_fractional_real : listRule52.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule52.conditions
    listRule52.body listRule52.result
      listRule52.integrals
  intro env hcs t hF
  simp [listRule52, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hE, -, -⟩ := hcs
  obtain rfl : m = n := by linarith
  have he : ∀ x : ℝ, d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by
    intro x
    linear_combination -x * hE
  refine ⟨⟨?_, h3⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h1, h2] with x h h'
    rw [he]
    exact (mul_pow_r h h').1
  rw [he, (mul_pow_r h1.self_of_nhds h2.self_of_nhds).2]

end

end OSR.Rubi.S1_2_1_4List

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_4List.listRule65_complex : OSR.Rubi.S1_2_1_4List.listRule65.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule65, OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_4List.listRule65_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule65.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule65, OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule65_fractional_real : OSR.Rubi.S1_2_1_4List.listRule65.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule65, OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_4List.listRule65_real : OSR.Rubi.S1_2_1_4List.listRule65.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule65, OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule65])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_4List.listRule65_nondegenerate_real

theorem OSR.Rubi.S1_2_1_4List.listRule66_complex : OSR.Rubi.S1_2_1_4List.listRule66.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule66, OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h1 := h (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_4List.listRule66_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule66.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule66, OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h1 := h (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule66_fractional_real : OSR.Rubi.S1_2_1_4List.listRule66.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule66, OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h1 := h (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_4List.listRule66_real : OSR.Rubi.S1_2_1_4List.listRule66.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_4List.listRule66, OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h1 := h (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_4List.listRule66])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_4List.listRule66_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_4List

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

end

end OSR.Rubi.S1_2_1_4List
