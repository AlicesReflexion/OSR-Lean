module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_7.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: rules that split into two integrals -/

namespace OSR.Rubi.S4_7_7
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.7 #34**: linearity of the numerator. -/
theorem expLinCosOverSin_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule36, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    rcases hi with rfl | rfl <;> simp only [rule36, Defined, true_and, and_true] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun _ => by simp [rule36, Defined]
  · simp only [rule36, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule36.integrals.map (·.1)) Φ "x" w)
        rule36.result) = fun w => 2 * env "i" * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rule36, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add hΦ.2).congr_deriv ?_
    simp [rule36, eval, Toolkit.toInt_neg_one]
    ring

theorem rule36_real : rule36.Holds .real := expLinCosOverSin_holds Interp.real

theorem rule36_complex : rule36.Holds .complex := expLinCosOverSin_holds Interp.complex

/-- **4.7.7 #35**: linearity of the numerator. -/
theorem expLinSinOverCos_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    rcases hi with rfl | rfl <;> simp only [rule37, Defined, true_and, and_true] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun _ => by simp [rule37, Defined]
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule37.integrals.map (·.1)) Φ "x" w)
        rule37.result) = fun w => 2 * env "i" * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rule37, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add hΦ.2).congr_deriv ?_
    simp [rule37, eval, Toolkit.toInt_neg_one]
    ring

theorem rule37_real : rule37.Holds .real := expLinSinOverCos_holds Interp.real

theorem rule37_complex : rule37.Holds .complex := expLinSinOverCos_holds Interp.complex

end
end OSR.Rubi.S4_7_7

namespace OSR.Rubi.S4_7_7
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body
      rule36.result rule36.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "F" = F₀, env "c" = c, env "a" = a, env "b" = b, env "h" = h, env "i" = i₀,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rule36_fractional_real : rule36.HoldsF .real := rule36_linear Laws.real

theorem rule36_fractional_complex : rule36.HoldsF .complex := rule36_linear Laws.complex

theorem rule37_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body
      rule37.result rule37.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "F" = F₀, env "c" = c, env "a" = a, env "b" = b, env "h" = h, env "i" = i₀,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_linear Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_linear Laws.complex

end
end OSR.Rubi.S4_7_7
