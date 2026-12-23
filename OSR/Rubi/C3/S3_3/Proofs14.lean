module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: rules that split into two integrals -/

namespace OSR.Rubi.S3_3
section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Linearity: `A (f + g L)/x = f (A/x) + g (L A/x)`. -/
theorem splitLogLog_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule54.conditions rule54.body rule54.result
      rule54.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule54, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp only [rule54, Defined] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    · filter_upwards [hF] with w hw
      simp only [rule54, Defined] at hw ⊢
      exact ⟨⟨hw.1.2.2.2, hw.1.1⟩, hw.2⟩
  · exact Eventually.of_forall fun _ => by simp [rule54, Defined]
  · simp only [rule54, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule54.integrals.map (·.1)) Φ "x" w)
        rule54.result) = fun w => env "f" * Φ "I1" w + env "g" * Φ "I2" w := by
      funext w
      simp [rule54, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule54, eval]
    ring

theorem rule54_real : rule54.Holds .real := splitLogLog_holds Interp.real

theorem rule54_complex : rule54.Holds .complex := splitLogLog_holds Interp.complex

end
end OSR.Rubi.S3_3

namespace OSR.Rubi.S3_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule54_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body
      rule54.result rule54.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "f" = f, env "g" = g, env "h" = h, env "i" = i₀, env "j" = j, env "m" = m at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rule54_fractional_real : rule54.HoldsF .real := rule54_linear Laws.real

theorem rule54_fractional_complex : rule54.HoldsF .complex := rule54_linear Laws.complex

end
end OSR.Rubi.S3_3
