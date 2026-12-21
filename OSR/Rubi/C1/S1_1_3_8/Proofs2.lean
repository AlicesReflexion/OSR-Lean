module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.WeightedTrinomial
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
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec29
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RubiWeightedFields
public import OSR.Toolkit.Section1_1_3_1

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_8

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem thrice (x : 𝕜) (n : ℤ) : x^(3*n) = (x^n)^3 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_8_r18 with non-degeneracy conditions (numerically checked) -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_8_r18_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n2"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "h") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5150
  description := "RUBI 1.1.3.8 #18"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#18"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1138r18Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule32_nondegenerate.conditions rule32_nondegenerate.body rule32_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule32_nondegenerate.conditions[0]!) (by simp [rule32_nondegenerate])
  simp [rule32_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule32_nondegenerate, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule32_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule32_nondegenerate, Defined, eval, h] at hf
  have em := (I.toInt?_eq _ _).mp hm
  have hm1 : I.toInt? (env "m"+1) = some (m+1) :=
    (I.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rule32_nondegenerate.conditions[1]!) (by simp [rule32_nondegenerate])
  simp [rule32_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule32_nondegenerate.conditions[2]!) (by simp [rule32_nondegenerate])
  simp [rule32_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule32_nondegenerate.conditions[4]!) (by simp [rule32_nondegenerate])
  simp [rule32_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "f"*y + env "g"*y^2
  have hh : env "h" ≠ 0 := by tauto
  have hA : (env "a"*env "c")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "h"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rule32_nondegenerate, Defined, eval, hn2, hn, hm, hp, h2n, Toolkit.rubiWeightedFields_twice] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rule32_nondegenerate, Defined, eval, hn, hm1, hpp, h2n, Toolkit.rubiWeightedFields_twice, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hU,hV⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.derivative t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c") (env "b"*env "d") (env "h") (env "e")
      ((env "a"*env "c")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    simp only [product, mul_zpow] at hp'
    norm_num [rule32_nondegenerate, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, Toolkit.rubiWeightedFields_twice]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      simp only [mul_inv_rev, mul_zpow]
      ring
    · simp only [mul_zpow]
      ring

theorem rule32_nondegenerate_real : rule32_nondegenerate.Holds .real := rubi1138r18Nondeg_holds .real

theorem rule32_nondegenerate_complex : rule32_nondegenerate.Holds .complex := rubi1138r18Nondeg_holds .complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_8_r19 with non-degeneracy conditions (numerically checked) -/
def rule33_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_8_r19_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.app2 .add (.var "e") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n2"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "h") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "g", "h", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5160
  description := "RUBI 1.1.3.8 #19"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:19" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#19"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1138r19Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule33_nondegenerate.conditions rule33_nondegenerate.body rule33_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule33_nondegenerate.conditions[0]!) (by simp [rule33_nondegenerate])
  simp [rule33_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule33_nondegenerate, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule33_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule33_nondegenerate, Defined, eval, h] at hf
  have em := (I.toInt?_eq _ _).mp hm
  have hm1 : I.toInt? (env "m"+1) = some (m+1) :=
    (I.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rule33_nondegenerate.conditions[1]!) (by simp [rule33_nondegenerate])
  simp [rule33_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule33_nondegenerate.conditions[2]!) (by simp [rule33_nondegenerate])
  simp [rule33_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule33_nondegenerate.conditions[4]!) (by simp [rule33_nondegenerate])
  simp [rule33_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "g"*y^2
  have hh : env "h" ≠ 0 := by tauto
  have hA : (env "a"*env "c")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "h"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rule33_nondegenerate, Defined, eval, hn2, hn, hm, hp, h2n, Toolkit.rubiWeightedFields_twice] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rule33_nondegenerate, Defined, eval, hn, hm1, hpp, h2n, Toolkit.rubiWeightedFields_twice, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hU,hV⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.derivative t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c") (env "b"*env "d") (env "h") (env "e")
      ((env "a"*env "c")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination env "e"*(env "a"*env "d"+env "b"*env "c")*y*coef1 - y^2*coef2)
    simp only [product, mul_zpow] at hp'
    norm_num [rule33_nondegenerate, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, Toolkit.rubiWeightedFields_twice]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      simp only [mul_inv_rev, mul_zpow]
      ring
    · simp only [mul_zpow]
      ring

theorem rule33_nondegenerate_real : rule33_nondegenerate.Holds .real := rubi1138r19Nondeg_holds .real

theorem rule33_nondegenerate_complex : rule33_nondegenerate.Holds .complex := rubi1138r19Nondeg_holds .complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at d = 1, e = 1, f = 1, g = 1, h = 1, m = 1, n = 1, n2 = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1138r18_counterexample_real and rubi1138r18_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule32_counterexample_real : ¬ rule32.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule32.conditions rule32.body rule32.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else if s = "n2" then 2 else 0) (1 : ℝ) (by simp [rule32, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule32, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule32, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1, f = 1, g = 1, h = 1, m = 1, n = 1, n2 = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1138r18_counterexample_real and rubi1138r18_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule32_counterexample_complex : ¬ rule32.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule32.conditions rule32.body rule32.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "n" ∨ s = "p" then 1 else if s = "n2" then 2 else 0) (1 : ℂ) (by simp [rule32, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule32, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule32, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at b = -2, d = -2, g = -2, h = -2, m = -2, n = -1, n2 = -2, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1138r19_counterexample_real and rubi1138r19_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule33_counterexample_real : ¬ rule33.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule33.conditions rule33.body rule33.result
  refine not_antiderivHoldsUnder (fun s => if s = "n" then -1 else if s = "b" ∨ s = "d" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "n2" ∨ s = "p" then -2 else 0) (1 : ℝ) (by simp [rule33, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule33, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, hw] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule33, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at b = -2, d = -2, g = -2, h = -2, m = -2, n = -1, n2 = -2, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1138r19_counterexample_real and rubi1138r19_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule33_counterexample_complex : ¬ rule33.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule33.conditions rule33.body rule33.result
  refine not_antiderivHoldsUnder (fun s => if s = "n" then -1 else if s = "b" ∨ s = "d" ∨ s = "g" ∨ s = "h" ∨ s = "m" ∨ s = "n2" ∨ s = "p" then -2 else 0) (1 : ℂ) (by simp [rule33, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule33, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, hw] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule33, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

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
/-- 1.1.3.8 #18: the same with a factor `(h x)^m`. -/
theorem rubi1138r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule32_nondegenerate.conditions
      rule32_nondegenerate.body
      rule32_nondegenerate.result := by
  intro env hcs t hF
  simp [rule32_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha, hc0⟩, hh⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hN2⟩, -, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hh0 := left_ne_zero_of_mul hX0
  refine ⟨⟨⟨⟨hXi, hN, hAi⟩, hN, hCi⟩, Or.inl ⟨⟨⟨ha, hc0⟩, hh⟩, hm⟩⟩, ?_⟩
  refine (((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul e).mul
    (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, K.pow_add_one m hX0, (Toolkit.section1_1_3_1_double combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow (h * t) m = W
  generalize P.pow t n = X at *
  have key : e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c * (m + 1)) * (e + f * X + g * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans W * U * V * (e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c * (m + 1))
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  rubi1138r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1.real_combine

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
  rubi1138r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1.complex_combine

omit [CharZero 𝕜] in
/-- 1.1.3.8 #19: the same with `f = 0`. -/
theorem rubi1138r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body
      rule33_nondegenerate.result := by
  intro env hcs t hF
  simp [rule33_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "h" = h, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha, hc0⟩, hh⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN2⟩, hN, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hh0 := left_ne_zero_of_mul hX0
  refine ⟨⟨⟨⟨hXi, hN, hAi⟩, hN, hCi⟩, Or.inl ⟨⟨⟨ha, hc0⟩, hh⟩, hm⟩⟩, ?_⟩
  refine (((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul e).mul
    (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, K.pow_add_one m hX0, (Toolkit.section1_1_3_1_double combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow (h * t) m = W
  generalize P.pow t n = X at *
  have key : e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c * (m + 1)) * (e + g * X ^ 2) := by
    linear_combination e * (b * c + a * d) * X * h1 - X ^ 2 * h2
  trans W * U * V * (e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c * (m + 1))
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  rubi1138r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1.real_combine

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex :=
  rubi1138r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1.complex_combine

end

end OSR.Rubi.S1_1_3_8
