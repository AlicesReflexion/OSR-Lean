module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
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
public import OSR.Toolkit.IntegrationRec29
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Rubi1137Fields
public import OSR.Toolkit.Section1_1_3_1
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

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

/-- integration.rubi_1_1_3_7_r16 with non-degeneracy conditions (numerically checked) -/
def rule50_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_7_r16_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n2")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "c")) (.int 0)]
  priority := 5130
  description := "RUBI 1.1.3.7 #16"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#16"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1137r16Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule50_nondegenerate.conditions rule50_nondegenerate.body rule50_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule50_nondegenerate.conditions[0]!) (by simp [rule50_nondegenerate])
  simp [rule50_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule50_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule50_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rule50_nondegenerate.conditions[1]!) (by simp [rule50_nondegenerate])
  simp [rule50_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule50_nondegenerate.conditions[2]!) (by simp [rule50_nondegenerate])
  simp [rule50_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule50_nondegenerate.conditions[3]!) (by simp [rule50_nondegenerate])
  simp [rule50_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "f"*y + env "g"*y^2
  have hD : env "a"*env "c" ≠ 0 := mul_ne_zero den.1 den.2
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rule50_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.rubi1137Fields_twice] at hw
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rule50_nondegenerate, Defined, eval, hn, hpp, hinv]
    grind -ring
  · obtain ⟨ht,hU,hV⟩ := domains.self_of_nhds
    have hp' := TrinomialPrimitive.derivative t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c")
      (env "b"*env "d") (env "e") 0 (env "a"*env "c") n p (T (t^n))
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      hD (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    simp only [product, mul_zpow, zero_mul, add_zero] at hp'
    norm_num [rule50_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.rubi1137Fields_twice]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      ring
    · ring

theorem rule50_nondegenerate_real : rule50_nondegenerate.Holds .real := rubi1137r16Nondeg_holds .real

theorem rule50_nondegenerate_complex : rule50_nondegenerate.Holds .complex := rubi1137r16Nondeg_holds .complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_7_r17 with non-degeneracy conditions (numerically checked) -/
def rule51_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_7_r17_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n2")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "g", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "c")) (.int 0)]
  priority := 5140
  description := "RUBI 1.1.3.7 #17"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#17"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1137r17Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule51_nondegenerate.conditions rule51_nondegenerate.body rule51_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule51_nondegenerate.conditions[0]!) (by simp [rule51_nondegenerate])
  simp [rule51_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule51_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule51_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rule51_nondegenerate.conditions[1]!) (by simp [rule51_nondegenerate])
  simp [rule51_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule51_nondegenerate.conditions[2]!) (by simp [rule51_nondegenerate])
  simp [rule51_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule51_nondegenerate.conditions[3]!) (by simp [rule51_nondegenerate])
  simp [rule51_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "g"*y^2
  have hD : env "a"*env "c" ≠ 0 := mul_ne_zero den.1 den.2
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rule51_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.rubi1137Fields_twice] at hw
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rule51_nondegenerate, Defined, eval, hn, hpp, hinv]
    grind -ring
  · obtain ⟨ht,hU,hV⟩ := domains.self_of_nhds
    have hp' := TrinomialPrimitive.derivative t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c")
      (env "b"*env "d") (env "e") 0 (env "a"*env "c") n p (T (t^n))
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      hD (by
        dsimp only [T]
        let y := t^n
        linear_combination (env "e"*(env "a"*env "d"+env "b"*env "c")*y)*coef1 - y^2*coef2)
    simp only [product, mul_zpow, zero_mul, add_zero] at hp'
    norm_num [rule51_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.rubi1137Fields_twice]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      ring
    · ring

theorem rule51_nondegenerate_real : rule51_nondegenerate.Holds .real := rubi1137r17Nondeg_holds .real

theorem rule51_nondegenerate_complex : rule51_nondegenerate.Holds .complex := rubi1137r17Nondeg_holds .complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem polyBinomSplit_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule44, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rule44, Defined, eval] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [rule44, Defined, recEnv]
  · simp only [rule44, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule44.integrals.map (·.1)) Φ "x" w)
        rule44.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w; simp [rule44, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule44, eval]
    ring

theorem rule44_real : rule44.Holds .real := polyBinomSplit_holds Interp.real

theorem rule44_complex : rule44.Holds .complex := polyBinomSplit_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at d = 1, e = 1, f = 1, g = 1, n = 1, n2 = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1137r16_counterexample_real and rubi1137r16_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule50_counterexample_real : ¬ rule50.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule50.conditions rule50.body rule50.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "n" ∨ s = "p" then 1 else if s = "n2" then 2 else 0) (1 : ℝ) (by simp [rule50, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule50, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule50, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1, f = 1, g = 1, n = 1, n2 = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1137r16_counterexample_real and rubi1137r16_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule50_counterexample_complex : ¬ rule50.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule50.conditions rule50.body rule50.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "g" ∨ s = "n" ∨ s = "p" then 1 else if s = "n2" then 2 else 0) (1 : ℂ) (by simp [rule50, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule50, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule50, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at c = -1, d = -1, e = -1, g = -1, n = -1, n2 = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1137r17_counterexample_real and rubi1137r17_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule51_counterexample_real : ¬ rule51.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule51.conditions rule51.body rule51.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "g" ∨ s = "n" then -1 else if s = "n2" then -2 else 0) (1 : ℝ) (by simp [rule51, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule51, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, hw] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule51, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at c = -1, d = -1, e = -1, g = -1, n = -1, n2 = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1137r17_counterexample_real and rubi1137r17_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule51_counterexample_complex : ¬ rule51.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule51.conditions rule51.body rule51.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "g" ∨ s = "n" then -1 else if s = "n2" then -2 else 0) (1 : ℂ) (by simp [rule51, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule51, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, hw] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule51, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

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

/-- 1.1.3.7 #7 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule36_fractional_counterexample_real : ¬rule36.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesH_rec_integral_defined rule36 h
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [rule36, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule36, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds,
        S1.defs_more, S1.more_vals])
  real_defined [rule36, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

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
/-- 1.1.3.7 #16: the integral of `(e + f x^n + g x^(2 n)) (a + b x^n)^p (c + d x^n)^p` has one
term. -/
theorem rubi1137r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule50_nondegenerate.conditions
      rule50_nondegenerate.body
      rule50_nondegenerate.result := by
  intro env hcs t hF
  simp [rule50_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha, hc0⟩ := hcs
  obtain ⟨⟨⟨hN, hN2⟩, -, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hAi⟩, hN, hCi⟩, Or.inl ⟨ha, hc0⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul e).mul (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, (Toolkit.section1_1_3_1_double combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow t n = X at *
  have key : e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c) * (e + f * X + g * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans U * V * (e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c)
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rule50_nondegenerate_fractional_real : rule50_nondegenerate.HoldsF .real :=
  rubi1137r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1.real_combine

theorem rule50_nondegenerate_fractional_complex : rule50_nondegenerate.HoldsF .complex :=
  rubi1137r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1.complex_combine

omit [CharZero 𝕜] in
/-- 1.1.3.7 #17: the same with `f = 0`. -/
theorem rubi1137r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule51_nondegenerate.conditions
      rule51_nondegenerate.body
      rule51_nondegenerate.result := by
  intro env hcs t hF
  simp [rule51_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha, hc0⟩ := hcs
  obtain ⟨⟨hN2, hN, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hAi⟩, hN, hCi⟩, Or.inl ⟨ha, hc0⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul e).mul (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, (Toolkit.section1_1_3_1_double combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow t n = X at *
  have key : e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c) * (e + g * X ^ 2) := by
    linear_combination e * (b * c + a * d) * X * h1 - X ^ 2 * h2
  trans U * V * (e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c)
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rule51_nondegenerate_fractional_real : rule51_nondegenerate.HoldsF .real :=
  rubi1137r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1.real_combine

theorem rule51_nondegenerate_fractional_complex : rule51_nondegenerate.HoldsF .complex :=
  rubi1137r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1.complex_combine

end

end OSR.Rubi.S1_1_3_7
