module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_1_12.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: rules that split into two integrals -/

namespace OSR.Rubi.S4_1_12
section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The addition formula proves `rule27`. -/
theorem sinAddPowOverX_holds (I : Interp 𝕜)
    (hadd : ∀ a b : 𝕜, I.sin (a + b) = I.sin a * I.cos b + I.cos a * I.sin b) :
    AntiderivRecHolds I "x" rule27.conditions rule27.body
      rule27.result rule27.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simpa [rule27, Defined, eval, Toolkit.toInt_neg_one] using hw
  · exact Eventually.of_forall fun _ => by simp [rule27, Defined]
  · simp only [rule27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule27.integrals.map (·.1)) Φ "x" w)
        rule27.result) =
        fun w => I.sin (env "c") * Φ "I1" w + I.cos (env "c") * Φ "I2" w := by
      funext w
      simp [rule27, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule27, eval, Toolkit.toInt_neg_one, hadd]
    ring

theorem rule27_real : rule27.Holds .real :=
  sinAddPowOverX_holds Interp.real Real.sin_add

theorem rule27_complex : rule27.Holds .complex :=
  sinAddPowOverX_holds Interp.complex Complex.sin_add

/-- The addition formula proves `rule28`. -/
theorem cosAddPowOverX_holds (I : Interp 𝕜)
    (hadd : ∀ a b : 𝕜, I.cos (a + b) = I.cos a * I.cos b - I.sin a * I.sin b) :
    AntiderivRecHolds I "x" rule28.conditions rule28.body
      rule28.result rule28.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simpa [rule28, Defined, eval, Toolkit.toInt_neg_one] using hw
  · exact Eventually.of_forall fun _ => by simp [rule28, Defined]
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule28.integrals.map (·.1)) Φ "x" w)
        rule28.result) =
        fun w => I.cos (env "c") * Φ "I1" w + -1 * I.sin (env "c") * Φ "I2" w := by
      funext w
      simp [rule28, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp only [rule28, eval, Interp.toInt?_cast, Function.update_self,
      Function.update_apply]
    simp [hadd]
    ring

theorem rule28_real : rule28.Holds .real :=
  cosAddPowOverX_holds Interp.real Real.cos_add

theorem rule28_complex : rule28.Holds .complex :=
  cosAddPowOverX_holds Interp.complex Complex.cos_add

/-- The half-angle formula proves `rule41`. -/
theorem powSinSq_holds (I : Interp 𝕜) (h2 : (2 : 𝕜) ≠ 0)
    (hsq : ∀ a y : 𝕜, I.sin (a + y * 2⁻¹) ^ 2 = 2⁻¹ - 2⁻¹ * I.cos (2 * a + y)) :
    AntiderivRecHolds I "x" rule41.conditions rule41.body rule41.result
      rule41.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule41, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule41, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rule41, Defined, eval, Toolkit.toInt_neg_one, h2]
  · simp only [rule41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule41.integrals.map (·.1)) Φ "x" w)
        rule41.result) = fun w => 1 * 2⁻¹ * Φ "I1" w + -1 * 1 * 2⁻¹ * Φ "I2" w := by
      funext w
      simp [rule41, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule41, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hsq]
    ring

theorem rule41_real : rule41.Holds .real := by
  refine powSinSq_holds Interp.real two_ne_zero fun a y => ?_
  simp only [Interp.real]
  rw [Real.sin_sq, Real.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

theorem rule41_complex : rule41.Holds .complex := by
  refine powSinSq_holds Interp.complex two_ne_zero fun a y => ?_
  simp only [Interp.complex]
  rw [Complex.sin_sq, Complex.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

/-- The half-angle formula proves `rule42`. -/
theorem powCosSq_holds (I : Interp 𝕜) (h2 : (2 : 𝕜) ≠ 0)
    (hsq : ∀ a y : 𝕜, I.cos (a + y * 2⁻¹) ^ 2 = 2⁻¹ + 2⁻¹ * I.cos (2 * a + y)) :
    AntiderivRecHolds I "x" rule42.conditions rule42.body rule42.result
      rule42.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule42, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rule42, Defined, eval, Toolkit.toInt_neg_one, h2]
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule42.integrals.map (·.1)) Φ "x" w)
        rule42.result) = fun w => 1 * 2⁻¹ * Φ "I1" w + 1 * 2⁻¹ * Φ "I2" w := by
      funext w
      simp [rule42, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule42, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hsq]
    ring

theorem rule42_real : rule42.Holds .real := by
  refine powCosSq_holds Interp.real two_ne_zero fun a y => ?_
  simp only [Interp.real]
  rw [Real.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

theorem rule42_complex : rule42.Holds .complex := by
  refine powCosSq_holds Interp.complex two_ne_zero fun a y => ?_
  simp only [Interp.complex]
  rw [Complex.cos_sq, show 2 * (a + y * 2⁻¹) = 2 * a + y by ring]
  ring

end
end OSR.Rubi.S4_1_12

namespace OSR.Rubi.S4_1_12
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body
      rule27.result rule27.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  rw [L.fn.sin_add]
  ring

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_linear Laws.real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_linear Laws.complex

theorem rule28_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body
      rule28.result rule28.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  rw [L.fn.cos_add]
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_linear Laws.real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_linear Laws.complex

theorem rule41_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body
      rule41.result rule41.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  rw [show 2 * a + b * P.pow x n = 2 * (a + b * P.pow x n * 2⁻¹) by ring, L.fn.cos_two]
  ring

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_linear Laws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_linear Laws.complex

theorem rule42_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body
      rule42.result rule42.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  rw [show 2 * a + b * P.pow x n = 2 * (a + b * P.pow x n * 2⁻¹) by ring, L.fn.cos_two]
  linear_combination -P.pow x m * L.fn.sq (a + b * P.pow x n * 2⁻¹)

theorem rule42_fractional_real : rule42.HoldsF .real := rule42_linear Laws.real

theorem rule42_fractional_complex : rule42.HoldsF .complex := rule42_linear Laws.complex

end
end OSR.Rubi.S4_1_12
