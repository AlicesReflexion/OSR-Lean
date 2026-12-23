module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: rules that split into two integrals -/

namespace OSR.Rubi.S1_1_3_4
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pfMonoBinomPair_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule42.conditions rule42.body
      rule42.result rule42.integrals := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
    (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule42])
  have hKv : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by simpa [eval] using hK.2.2
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42, Defined, eval, hkn] at h
  have hD : ∀ w, Defined I (Function.update env "x" w) rule42.body →
      (m < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧ env "a" + env "b" * w ^ n ≠ 0 ∧
        env "c" + env "d" * w ^ n ≠ 0 := by
    intro w h
    simp [rule42, Defined, eval, hkm, hkn, Toolkit.toInt_neg_one] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hkm, hkn, Toolkit.toInt_neg_one]
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h4⟩
  · exact Eventually.of_forall fun _ => by
      simp [rule42, Defined, eval, recEnv, Toolkit.toInt_neg_one, hKv]
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule42.integrals.map (·.1)) Φ "x" w)
        rule42.result) = fun w =>
          env "b" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I1" w +
            -env "d" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I2" w := by
      funext w
      simp [rule42, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨-, -, h3, h4⟩ := hD t hF.self_of_nhds
    simp [rule42, eval, hkm, hkn, Toolkit.toInt_neg_one]
    field_simp
    ring

theorem rule42_real : rule42.Holds .real := pfMonoBinomPair_holds Interp.real

theorem rule42_complex : rule42.Holds .complex :=
  pfMonoBinomPair_holds Interp.complex

end
end OSR.Rubi.S1_1_3_4

namespace OSR.Rubi.S1_1_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule42_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body
      rule42.result rule42.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rule42_fractional_real : rule42.HoldsF .real := rule42_linear Laws.real

theorem rule42_fractional_complex : rule42.HoldsF .complex := rule42_linear Laws.complex

end
end OSR.Rubi.S1_1_3_4

namespace OSR.Rubi.S1_1_3_4
section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pfPowerWeighted_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule71.conditions rule71.body
      rule71.result rule71.integrals := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule71])
  simp [Cond.Holds, Defined, eval] at hK
  rcases hm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule71, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule71, Defined, eval, hn] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule71, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule71, Defined, eval, Toolkit.toInt_neg_one, hm, hn] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rule71, Defined, eval, recEnv, Toolkit.toInt_neg_one, hK]
  · simp only [rule71, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule71, Defined, eval, Toolkit.toInt_neg_one, hm, hn] at ht
    have hA : ¬ env "a" + env "b" * t ^ n = 0 := by tauto
    have hB : ¬ env "c" + env "d" * t ^ n = 0 := by tauto
    have hfun : (fun w => eval I (recEnv env (rule71.integrals.map (·.1)) Φ "x" w)
        rule71.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule71, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule71, eval, Toolkit.toInt_neg_one, hm, hn]
    field_simp
    ring

theorem rule71_real : rule71.Holds .real := pfPowerWeighted_holds Interp.real

theorem rule71_complex : rule71.Holds .complex := pfPowerWeighted_holds Interp.complex

end
end OSR.Rubi.S1_1_3_4

namespace OSR.Rubi.S1_1_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule71_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule71.conditions rule71.body
      rule71.result rule71.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule71, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rule71_fractional_real : rule71.HoldsF .real := rule71_linear Laws.real

theorem rule71_fractional_complex : rule71.HoldsF .complex := rule71_linear Laws.complex

end
end OSR.Rubi.S1_1_3_4
