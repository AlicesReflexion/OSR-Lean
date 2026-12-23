module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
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
public import OSR.Toolkit.MathlibImports
public import OSR.TrinomialPrimitive
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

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
    norm_num [rule50_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.zpow_two_mul_eq_sq] at hw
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
    norm_num [rule50_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.zpow_two_mul_eq_sq]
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
    norm_num [rule51_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.zpow_two_mul_eq_sq] at hw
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
    norm_num [rule51_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.zpow_two_mul_eq_sq]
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
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, (Toolkit.pow_two_mul_eq_sq combine hN0).2]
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
  rubi1137r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule50_nondegenerate_fractional_complex : rule50_nondegenerate.HoldsF .complex :=
  rubi1137r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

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
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, (Toolkit.pow_two_mul_eq_sq combine hN0).2]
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
  rubi1137r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule51_nondegenerate_fractional_complex : rule51_nondegenerate.HoldsF .complex :=
  rubi1137r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

end

end OSR.Rubi.S1_1_3_7

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_7.rule50_complex : OSR.Rubi.S1_1_3_7.rule50.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_7.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_7.rule50, OSR.Rubi.S1_1_3_7.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_7.rule50_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_7.rule50_fractional_complex : OSR.Rubi.S1_1_3_7.rule50.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_7.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_7.rule50, OSR.Rubi.S1_1_3_7.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_7.rule50_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_7.rule50_fractional_real : OSR.Rubi.S1_1_3_7.rule50.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_7.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_7.rule50, OSR.Rubi.S1_1_3_7.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_7.rule50_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_7.rule50_real : OSR.Rubi.S1_1_3_7.rule50.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_7.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_7.rule50, OSR.Rubi.S1_1_3_7.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule50])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_7.rule50_nondegenerate_real

theorem OSR.Rubi.S1_1_3_7.rule51_complex : OSR.Rubi.S1_1_3_7.rule51.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_7.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_7.rule51, OSR.Rubi.S1_1_3_7.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_7.rule51_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_7.rule51_fractional_complex : OSR.Rubi.S1_1_3_7.rule51.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_7.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_7.rule51, OSR.Rubi.S1_1_3_7.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_7.rule51_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_7.rule51_fractional_real : OSR.Rubi.S1_1_3_7.rule51.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_7.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_7.rule51, OSR.Rubi.S1_1_3_7.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_7.rule51_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_7.rule51_real : OSR.Rubi.S1_1_3_7.rule51.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_7.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_7.rule51, OSR.Rubi.S1_1_3_7.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_7.rule51])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_7.rule51_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule34_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨⟨⟨⟨-, H2⟩, -⟩, -⟩, H5, H6, H7, H8⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  replace H2 := H2.resolve_left (Laws.not_int 1 3 (by decide) (by norm_num))
  refine ⟨⟨⟨H10, H11⟩, ⟨(L.root_ofNat 3), H7, Or.inr H2⟩, H10, H11⟩, ⟨⟨⟨⟨H7,
      Or.inr H2⟩, (L.root_ofNat 3)⟩, ⟨H7, Or.inr H2⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne H2)))⟩, ⟨H7,
      Or.inr H2⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne H2)))⟩, ?_⟩
  have hx1 : P.pow (b * a⁻¹) 3⁻¹ ≠ 0 := (L.pow_ne H2)
  generalize I.root (a + b * x ^ 6) 2 = X1 at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = X2 at *
  generalize I.root 3 2 = X3 at *
  field_simp
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_linear NearLaws.real

theorem rule34_fractional_complex : rule34.HoldsF .complex := rule34_linear NearLaws.complex

/-- RUBI 1.1.3.7 #7, with b a^(-1) > 0. -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_7_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "c"))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.var "c")))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 4)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201365
  description := "RUBI 1.1.3.7 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#7"

theorem rule36_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions rule36_nondegenerate.body rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule36_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  refine ⟨⟨⟨⟨H4, Or.inr (L.pow_of_pos Hg1)⟩, H7, H8⟩, ⟨H4, Or.inr (L.pow_of_pos Hg1)⟩, H7, H8⟩,
      ⟨⟨⟨H4, Or.inr (L.pow_of_pos Hg1)⟩, ⟨H4, Or.inr (L.pow_of_pos Hg1)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (L.pow_of_pos Hg1)))⟩, ⟨H4, Or.inr (L.pow_of_pos Hg1)⟩,
      ⟨H4, Or.inr (L.pow_of_pos Hg1)⟩, mul_ne_zero (by norm_num) ((L.pow_ne (L.pow_of_pos Hg1)))⟩,
      ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (L.pow_of_pos Hg1))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real := rule36_nondegenerate_linear Laws.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex := rule36_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S1_1_3_7

namespace OSR.Rubi.S1_1_3_7
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule44_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body
      rule44.result rule44.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule44, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "A" = A, env "B" = B, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "p" = p at *
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule44_fractional_real : rule44.HoldsF .real := rule44_linear Laws.real

theorem rule44_fractional_complex : rule44.HoldsF .complex := rule44_linear Laws.complex

end
end OSR.Rubi.S1_1_3_7
