module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1_3_5.Stated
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
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: rules that split into two integrals -/

namespace OSR.Rubi.S1_1_3_5
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem powerRatioNondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule9_powerRatioSplit.conditions rule9_powerRatioSplit.body rule9_powerRatioSplit.result rule9_powerRatioSplit.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "d") (.int 0)) (by simp [rule9_powerRatioSplit])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_powerRatioSplit, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_powerRatioSplit, Defined, eval, hk_n, hk_p] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_powerRatioSplit, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rule9_powerRatioSplit, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rule9_powerRatioSplit, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, hN0] at hw ⊢
    first | done | exact hw | tauto | (trace_state; sorry)
  · simp only [rule9_powerRatioSplit, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rule9_powerRatioSplit, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (rule9_powerRatioSplit.integrals.map (·.1)) Φ "x" w) rule9_powerRatioSplit.result) =
        fun w => (((env "f" * (env "d")⁻¹) * Φ "I1" w) + ((((env "d" * env "e") + (((-1) * env "c") * env "f")) * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule9_powerRatioSplit, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rule9_powerRatioSplit, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p]
    first | (field_simp; ring) | (trace_state; sorry)

theorem pfGeneralNondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule2_partialFractionsGeneral.conditions rule2_partialFractionsGeneral.body rule2_partialFractionsGeneral.result rule2_partialFractionsGeneral.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule2_partialFractionsGeneral])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_partialFractionsGeneral, Defined, eval, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_partialFractionsGeneral, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rule2_partialFractionsGeneral, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rule2_partialFractionsGeneral, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hN0] at hw ⊢
    first | done | exact hw | tauto | (trace_state; sorry)
  · simp only [rule2_partialFractionsGeneral, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rule2_partialFractionsGeneral, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (rule2_partialFractionsGeneral.integrals.map (·.1)) Φ "x" w) rule2_partialFractionsGeneral.result) =
        fun w => (((((env "b" * env "e") + (((-1) * env "a") * env "f")) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))⁻¹) * Φ "I1" w) + ((((-1) * ((env "d" * env "e") + (((-1) * env "c") * env "f"))) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule2_partialFractionsGeneral, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rule2_partialFractionsGeneral, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n]
    first | (field_simp; ring) | (trace_state; sorry)

theorem rule9_powerRatioSplit_real : rule9_powerRatioSplit.Holds .real := powerRatioNondeg_holds Interp.real

theorem rule9_powerRatioSplit_complex : rule9_powerRatioSplit.Holds .complex := powerRatioNondeg_holds Interp.complex

theorem rule2_partialFractionsGeneral_real : rule2_partialFractionsGeneral.Holds .real := pfGeneralNondeg_holds Interp.real

theorem rule2_partialFractionsGeneral_complex : rule2_partialFractionsGeneral.Holds .complex := pfGeneralNondeg_holds Interp.complex

end
end OSR.Rubi.S1_1_3_5

namespace OSR.Rubi.S1_1_3_5
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_partialFractionsGeneral_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2_partialFractionsGeneral.conditions rule2_partialFractionsGeneral.body
      rule2_partialFractionsGeneral.result rule2_partialFractionsGeneral.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2_partialFractionsGeneral, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rule2_partialFractionsGeneral_fractional_real : rule2_partialFractionsGeneral.HoldsF .real := rule2_partialFractionsGeneral_linear Laws.real

theorem rule2_partialFractionsGeneral_fractional_complex : rule2_partialFractionsGeneral.HoldsF .complex := rule2_partialFractionsGeneral_linear Laws.complex

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

theorem rule9_powerRatioSplit_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9_powerRatioSplit.conditions rule9_powerRatioSplit.body
      rule9_powerRatioSplit.result rule9_powerRatioSplit.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9_powerRatioSplit, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "e" = e, env "f" = f,
      env "c" = c, env "d" = d at *
  refine ⟨by tauto, by tauto, ?_⟩
  have hB := hF.2.2
  generalize P.pow (a + b * P.pow x n) p = V at *
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rule9_powerRatioSplit_fractional_real : rule9_powerRatioSplit.HoldsF .real := rule9_powerRatioSplit_linear Laws.real

theorem rule9_powerRatioSplit_fractional_complex : rule9_powerRatioSplit.HoldsF .complex := rule9_powerRatioSplit_linear Laws.complex

end
end OSR.Rubi.S1_1_3_5
