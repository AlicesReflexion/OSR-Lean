module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.FractionalPower.TrinomialToolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: rules that split into two integrals -/

namespace OSR.Rubi.S1_2_3_3
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem linTrinomSplit_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule66])
  have hn2 : env "n2" = 2 * env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule66, Defined, eval, hn2, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule66, Defined, eval, hn2, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule66, Defined, eval, hn2, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule66, Defined, eval, hn2, hkq] at h
  have k2 : I.toInt? (2 * env "n") = some (2 * kn) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule66, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    simp [rule66, Defined, eval, hn2, hkm, hkn, hkp, hkq, k2] at hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hn2, hkm, hkn, hkp, hkq, k2]
    · exact ⟨⟨hw.1.2.1, hw.1.2.2⟩, hw.2⟩
    · exact hw
  · exact Eventually.of_forall fun _ => by simp [rule66, Defined]
  · simp only [rule66, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule66.integrals.map (·.1)) Φ "x" w)
        rule66.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w
      simp [rule66, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    simp [rule66, eval, hn2, hkm, hkn, hkp, hkq, k2]
    ring

theorem rule66_real : rule66.Holds .real := linTrinomSplit_holds Interp.real

theorem rule66_complex : rule66.Holds .complex := linTrinomSplit_holds Interp.complex

theorem linBinomSplit_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule67])
  have hn2 : env "n2" = 2 * env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67, Defined, eval, hn2, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67, Defined, eval, hn2, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67, Defined, eval, hn2, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule67, Defined, eval, hn2, hkq] at h
  have k2 : I.toInt? (2 * env "n") = some (2 * kn) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule67, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    simp [rule67, Defined, eval, hn2, hkm, hkn, hkp, hkq, k2] at hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hn2, hkm, hkn, hkp, hkq, k2]
    · exact ⟨⟨hw.1.2.1, hw.1.2.2⟩, hw.2⟩
    · exact hw
  · exact Eventually.of_forall fun _ => by simp [rule67, Defined]
  · simp only [rule67, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule67.integrals.map (·.1)) Φ "x" w)
        rule67.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w
      simp [rule67, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    simp [rule67, eval, hn2, hkm, hkn, hkp, hkq, k2]
    ring

theorem rule67_real : rule67.Holds .real := linBinomSplit_holds Interp.real

theorem rule67_complex : rule67.Holds .complex := linBinomSplit_holds Interp.complex

end
end OSR.Rubi.S1_2_3_3

namespace OSR.Rubi.S1_2_3_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule66_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body
      rule66.result rule66.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule66, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "m" = m, env "d" = d, env "e" = e, env "n" = n,
      env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  subst hc
  refine ⟨by tauto, ?_⟩
  ring

theorem rule66_fractional_real : rule66.HoldsF .real := rule66_linear Laws.real

theorem rule66_fractional_complex : rule66.HoldsF .complex := rule66_linear Laws.complex

theorem rule67_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule67.conditions rule67.body
      rule67.result rule67.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule67, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "m" = m, env "d" = d, env "e" = e, env "n" = n,
      env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  subst hc
  refine ⟨by tauto, ?_⟩
  ring

theorem rule67_fractional_real : rule67.HoldsF .real := rule67_linear Laws.real

theorem rule67_fractional_complex : rule67.HoldsF .complex := rule67_linear Laws.complex

end
end OSR.Rubi.S1_2_3_3
