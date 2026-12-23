module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1_3_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: rules that split into two integrals -/

namespace OSR.Rubi.S1_1_3_3
section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Partial fractions of `1/((a + b x^n) (c + d x^n))`, in any interpretation. -/
theorem pfPower_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule22.conditions rule22.body rule22.result
      rule22.integrals := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule22])
  simp [Cond.Holds, Defined, eval] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule22, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule22, Defined, eval, Toolkit.toInt_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [rule22, Defined, eval, recEnv, Toolkit.toInt_neg_one, hK]
  · simp only [rule22, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule22, Defined, eval, Toolkit.toInt_neg_one] at ht
    obtain ⟨-, hA, hB⟩ := ht
    have hfun : (fun w => eval I (recEnv env (rule22.integrals.map (·.1)) Φ "x" w)
        rule22.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule22, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule22, eval, Toolkit.toInt_neg_one]
    field_simp
    ring

theorem rule22_real : rule22.Holds .real := pfPower_holds Interp.real

theorem rule22_complex : rule22.Holds .complex := pfPower_holds Interp.complex

end
end OSR.Rubi.S1_1_3_3

namespace OSR.Rubi.S1_1_3_3
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (c + d x^n)/(a + b x^n) for n < 0, when a ≠ 0 -/
def rule17_binomialRatioNegativePowerNondegenerate : CRule where
  id := "integration.binomial_ratio_negative_power_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .gt (.int 0) (.var "n"),
    .ne (.var "a") (.int 0)]
  priority := 9113
  description := "∫ (c + d x^n)/(a + b x^n) for n < 0, when a ≠ 0"
  provenance := S1.Helpers.integrationRec93_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#14"

end
end OSR.Rubi.S1_1_3_3

namespace OSR.Rubi.S1_1_3_3
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem binomRatioNondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule17_binomialRatioNegativePowerNondegenerate.conditions rule17_binomialRatioNegativePowerNondegenerate.body rule17_binomialRatioNegativePowerNondegenerate.result rule17_binomialRatioNegativePowerNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule17_binomialRatioNegativePowerNondegenerate])
  simp [Cond.Holds, Defined, eval] at hN0
  have hA0 := hc (.ne (.var "a") (.int 0)) (by simp [rule17_binomialRatioNegativePowerNondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hg := hc (.gt (.int 0) (.var "n")) (by simp [rule17_binomialRatioNegativePowerNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17_binomialRatioNegativePowerNondegenerate, Defined, eval, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : j < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_n] at hg
    have h' : I.lt ((j : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have em : I.toInt? (-1 * env "n") = some (-j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em' : I.toInt? (-env "n") = some (-j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule17_binomialRatioNegativePowerNondegenerate.body →
      w ≠ 0 ∧ env "a" + env "b" * w ^ j ≠ 0 := by
    intro w h
    simp [rule17_binomialRatioNegativePowerNondegenerate, Defined, eval, hk_n, Toolkit.toInt_neg_one, hj] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.2⟩ | tauto
  have hBne : ∀ w : 𝕜, w ≠ 0 → env "a" + env "b" * w ^ j ≠ 0 → env "b" + env "a" * (w ^ j)⁻¹ ≠ 0 := by
    intro w hw hA h
    apply hA
    have hT : w ^ j ≠ 0 := zpow_ne_zero _ hw
    have e : env "a" + env "b" * w ^ j = (env "b" + env "a" * (w ^ j)⁻¹) * w ^ j := by
      field_simp
      try ring
    rw [e, h, zero_mul]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17_binomialRatioNegativePowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hAw⟩ := hBody w hw
    simp [Defined, eval, em, em', Toolkit.toInt_neg_one]
    first | exact hBne w hw0 hAw | exact ⟨fun _ => hw0, hBne w hw0 hAw⟩ | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule17_binomialRatioNegativePowerNondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, hA0]
  · simp only [rule17_binomialRatioNegativePowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hAt⟩ := hBody t hF.self_of_nhds
    have hBt := hBne t ht0 hAt
    have hTt : t ^ j ≠ 0 := zpow_ne_zero _ ht0
    have hfun : (fun w => eval I (recEnv env (rule17_binomialRatioNegativePowerNondegenerate.integrals.map (·.1)) Φ "x" w) rule17_binomialRatioNegativePowerNondegenerate.result) =
        fun w => (((env "c" * w) * (env "a")⁻¹) + ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) * (env "a")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rule17_binomialRatioNegativePowerNondegenerate, eval, recEnv, Toolkit.toInt_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hasDerivAt_id' t).const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rule17_binomialRatioNegativePowerNondegenerate, eval, hk_n, em, em', Toolkit.toInt_neg_one]
    have hAt1 : env "b" * t ^ j + env "a" ≠ 0 := by rwa [add_comm] at hAt
    have hAt2 : t ^ j * env "b" + env "a" ≠ 0 := by rwa [add_comm, mul_comm] at hAt
    first | (field_simp; ring) | (field_simp [hAt, hAt1, hAt2, hBt, hTt, hA0]; ring) | (trace_state; sorry)

theorem rule17_binomialRatioNegativePowerNondegenerate_real : rule17_binomialRatioNegativePowerNondegenerate.Holds .real :=
  binomRatioNondeg_holds Interp.real Interp.real_lt_rat

theorem rule17_binomialRatioNegativePowerNondegenerate_complex : rule17_binomialRatioNegativePowerNondegenerate.Holds .complex :=
  binomRatioNondeg_holds Interp.complex Interp.complex_lt_rat

end
end OSR.Rubi.S1_1_3_3

namespace OSR.Rubi.S1_1_3_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule22_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body
      rule22.result rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2⟩ := hF
  have hA := left_ne_zero_of_mul H2
  have hB := right_ne_zero_of_mul H2
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_linear Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_linear Laws.complex

theorem rule17_binomialRatioNegativePower_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17_binomialRatioNegativePower.conditions rule17_binomialRatioNegativePower.body
      rule17_binomialRatioNegativePower.result rule17_binomialRatioNegativePower.integrals := by
  refine L.reduction (derivative% rule17_binomialRatioNegativePower) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17_binomialRatioNegativePower, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H1, -, H2⟩ := hF
  have hx := L.pow.ne_zero _ _ H1
  have hW := L.alg.ne_zero _ _ H1
  have h1 := L.shift (v := x) (e := -n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl (by push_cast; ring)
    (by simp)
  simp only [h1.2]
  have hD : b + a * (P.pow x n)⁻¹ ≠ 0 := fun h => H2 (by field_simp at h; linear_combination h)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  have hE : b * W + a ≠ 0 := fun h => H2 (by linear_combination h)
  field_simp
  ring

theorem rule17_binomialRatioNegativePower_fractional_real : rule17_binomialRatioNegativePower.HoldsF .real := rule17_binomialRatioNegativePower_reduction Laws.real

theorem rule17_binomialRatioNegativePower_fractional_complex : rule17_binomialRatioNegativePower.HoldsF .complex := rule17_binomialRatioNegativePower_reduction Laws.complex

end
end OSR.Rubi.S1_1_3_3
