module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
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
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_6

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_6_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_6_r3_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5420
  description := "RUBI 1.2.3.6 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#3"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1236r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule3_nondegenerate.conditions[0]!) (by simp [rule3_nondegenerate])
  simp [rule3_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule3_nondegenerate, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule3_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule3_nondegenerate, Defined, eval, h] at hf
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
  have coef1 := hcs (rule3_nondegenerate.conditions[1]!) (by simp [rule3_nondegenerate])
  simp [rule3_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule3_nondegenerate.conditions[2]!) (by simp [rule3_nondegenerate])
  simp [rule3_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule3_nondegenerate.conditions[4]!) (by simp [rule3_nondegenerate])
  simp [rule3_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "d" + env "e"*y + env "f"*y^2
  have hh : env "g" ≠ 0 := by tauto
  have hA : (env "a")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "g"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rule3_nondegenerate, Defined, eval, hn2, hn, hm, hp, h2n, Toolkit.zpow_two_mul_eq_sq] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rule3_nondegenerate, Defined, eval, hn, hm1, hpp, h2n, Toolkit.zpow_two_mul_eq_sq, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hq⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.derivative t (env "a") (env "b") (env "c") (env "g") (env "d")
      ((env "a")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (hq (by omega)))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    norm_num [rule3_nondegenerate, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, Toolkit.zpow_two_mul_eq_sq]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    funext w
    simp only [mul_inv_rev]
    ring

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := rubi1236r3Nondeg_holds .real

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := rubi1236r3Nondeg_holds .complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_6_r4 with non-degeneracy conditions (numerically checked) -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_6_r4_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "f", "g", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5430
  description := "RUBI 1.2.3.6 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#4"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1236r4Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule4_nondegenerate.conditions rule4_nondegenerate.body rule4_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule4_nondegenerate.conditions[0]!) (by simp [rule4_nondegenerate])
  simp [rule4_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule4_nondegenerate, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule4_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule4_nondegenerate, Defined, eval, h] at hf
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
  have coef1 := hcs (rule4_nondegenerate.conditions[1]!) (by simp [rule4_nondegenerate])
  simp [rule4_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule4_nondegenerate.conditions[2]!) (by simp [rule4_nondegenerate])
  simp [rule4_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule4_nondegenerate.conditions[4]!) (by simp [rule4_nondegenerate])
  simp [rule4_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "d" + env "f"*y^2
  have hh : env "g" ≠ 0 := by tauto
  have hA : (env "a")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "g"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rule4_nondegenerate, Defined, eval, hn2, hn, hm, hp, h2n, Toolkit.zpow_two_mul_eq_sq] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rule4_nondegenerate, Defined, eval, hn, hm1, hpp, h2n, Toolkit.zpow_two_mul_eq_sq, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hq⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.derivative t (env "a") (env "b") (env "c") (env "g") (env "d")
      ((env "a")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (hq (by omega)))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination (env "b"*env "d"*y + 2*env "c"*env "d"*y^2)*coef1 - ((m:𝕜)+1)*y^2*coef2)
    norm_num [rule4_nondegenerate, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, Toolkit.zpow_two_mul_eq_sq]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    funext w
    simp only [mul_inv_rev]
    ring

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := rubi1236r4Nondeg_holds .real

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := rubi1236r4Nondeg_holds .complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
/-- 1.2.3.6 #3: the integral of `(g x)^m (d + e x^n + f x^(2 n)) (a + b x^n + c x^(2 n))^p` has one
term. -/
theorem rubi1236r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
      rule3_nondegenerate.result := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨ha, hg⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hN2⟩, -, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨⟨ha, hg⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul d).mul (Toolkit.hasDerivAt_pow_trinomial K hN0
    hN2.self_of_nhds hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0, K.pow_add_one m hX0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  generalize P.pow (g * t) m = W
  rw [(Toolkit.pow_two_mul_eq_sq combine hN0).2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))) = a * (m + 1) * (d + e * X + f * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans W * U * (d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) / (a * (m + 1))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi1236r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rubi1236r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- 1.2.3.6 #4: the same with `e = 0`. -/
theorem rubi1236r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
      rule4_nondegenerate.result := by
  intro env hcs t hF
  simp [rule4_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨ha, hg⟩, hm⟩ := hcs
  obtain ⟨⟨hX, -⟩, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨⟨ha, hg⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_scale hXi.self_of_nhds).const_mul d).mul (Toolkit.hasDerivAt_pow_trinomial K hN0
    hN2.self_of_nhds hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0, K.pow_add_one m hX0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  generalize P.pow (g * t) m = W
  rw [(Toolkit.pow_two_mul_eq_sq combine hN0).2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))) = a * (m + 1) * (d + f * X ^ 2) := by
    linear_combination (b * d * X + 2 * c * d * X ^ 2) * h1 - (m + 1) * X ^ 2 * h2
  trans W * U * (d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) / (a * (m + 1))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  rubi1236r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  rubi1236r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

end

end OSR.Rubi.S1_2_3_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_3_6.rule3_complex : OSR.Rubi.S1_2_3_6.rule3.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_6.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_6.rule3, OSR.Rubi.S1_2_3_6.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_6.rule3_nondegenerate_complex

theorem OSR.Rubi.S1_2_3_6.rule3_fractional_complex : OSR.Rubi.S1_2_3_6.rule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_6.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_6.rule3, OSR.Rubi.S1_2_3_6.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_6.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_6.rule3_fractional_real : OSR.Rubi.S1_2_3_6.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_6.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_6.rule3, OSR.Rubi.S1_2_3_6.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_6.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_6.rule3_real : OSR.Rubi.S1_2_3_6.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_6.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_6.rule3, OSR.Rubi.S1_2_3_6.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_6.rule3_nondegenerate_real

theorem OSR.Rubi.S1_2_3_6.rule4_complex : OSR.Rubi.S1_2_3_6.rule4.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_6.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_6.rule4, OSR.Rubi.S1_2_3_6.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_6.rule4_nondegenerate_complex

theorem OSR.Rubi.S1_2_3_6.rule4_fractional_complex : OSR.Rubi.S1_2_3_6.rule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_6.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_6.rule4, OSR.Rubi.S1_2_3_6.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_6.rule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_6.rule4_fractional_real : OSR.Rubi.S1_2_3_6.rule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_6.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_6.rule4, OSR.Rubi.S1_2_3_6.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_6.rule4_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_6.rule4_real : OSR.Rubi.S1_2_3_6.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_6.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_6.rule4, OSR.Rubi.S1_2_3_6.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_6.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_6.rule4_nondegenerate_real
