module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: rules that split into two integrals -/

namespace OSR.Rubi.S3_1_4
section
open OSR OSR.Calculus

/-- `rule22_splitPowerLinearLogOverXMonomial` with RUBI's own conditions, for integer exponents. -/
def rule22_splitPowerLinearLogOverXMonomial_nondegenerate : CRule where
  id := "integration.split_power_linear_log_over_x_monomial_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "q") (.int 0),
    .int (.app2 .mul (.int 2) (.var "q"))]
  priority := 2460
  description := "Split (d + e x)^q (a + b log(c x^n))^p / x (RUBI 3.1.4)"
  provenance := Toolkit.Statements.Helpers.integrationRec7_migrated "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:16" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#16"

/-- `rule22_splitPowerLinearLogOverX` with RUBI's own conditions, for integer exponents. -/
def rule22_splitPowerLinearLogOverX_nondegenerate : CRule where
  id := "integration.split_power_linear_log_over_x_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "q") (.int 0),
    .int (.app2 .mul (.int 2) (.var "q"))]
  priority := 2400
  description := "Split (d + e x)^q (a + b log(c x^n))^p / x"
  provenance := Toolkit.Statements.Helpers.integrationRec7_migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:15" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#15"

end
end OSR.Rubi.S3_1_4

namespace OSR.Rubi.S3_1_4
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `(d + e x)^q = d (d + e x)^(q-1) + e x (d + e x)^(q-1)` for `q ≥ 1`. -/
theorem powLinLogOverX_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule22_splitPowerLinearLogOverX_nondegenerate.conditions rule22_splitPowerLinearLogOverX_nondegenerate.body rule22_splitPowerLinearLogOverX_nondegenerate.result
      rule22_splitPowerLinearLogOverX_nondegenerate.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.var "q") (.int 0)) (by simp [rule22_splitPowerLinearLogOverX_nondegenerate])
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule22_splitPowerLinearLogOverX_nondegenerate, Defined, eval, hkq] at h
  have hq := Toolkit.eq_intCast_of_toInt hkq
  have hpos : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgt
    rw [hq] at hgt
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hq1 : I.toInt? (env "q" + -1) = some (q - 1) :=
    (I.toInt?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hq1n : ¬ q - 1 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule22_splitPowerLinearLogOverX_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rule22_splitPowerLinearLogOverX_nondegenerate, Defined, eval, hkq, hq1, hq1n] at hw ⊢
      exact ⟨hw.1.2, hw.2⟩
    · filter_upwards [hF] with w hw
      simp [rule22_splitPowerLinearLogOverX_nondegenerate, Defined, eval, hkq, hq1, hq1n] at hw ⊢
      exact hw.1.2
  · exact Eventually.of_forall fun _ => by simp [rule22_splitPowerLinearLogOverX_nondegenerate, Defined]
  · simp only [rule22_splitPowerLinearLogOverX_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    have hfun : (fun w => eval I (recEnv env (rule22_splitPowerLinearLogOverX_nondegenerate.integrals.map (·.1)) Φ "x" w)
        rule22_splitPowerLinearLogOverX_nondegenerate.result) = fun w => env "d" * Φ "I1" w + env "e" * Φ "I2" w := by
      funext w
      simp [rule22_splitPowerLinearLogOverX_nondegenerate, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    have ht0 : t ≠ 0 := by
      simp [rule22_splitPowerLinearLogOverX_nondegenerate, Defined, eval, Toolkit.toInt_neg_one I] at ht
      exact ht.2
    simp [rule22_splitPowerLinearLogOverX_nondegenerate, eval, hkq, hq1, Toolkit.toInt_neg_one I]
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, q = (j : ℤ) + 1 := ⟨(q - 1).toNat, by omega⟩
    generalize (match I.toInt? (env "p") with
      | some n => (env "a" + env "b" * I.ln (env "c" * match I.toInt? (env "n") with
          | some n => t ^ n
          | none => 0)) ^ n
      | none => 0) = P
    rw [add_sub_cancel_right, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, pow_succ]
    field_simp

theorem rule22_splitPowerLinearLogOverX_nondegenerate_real : rule22_splitPowerLinearLogOverX_nondegenerate.Holds .real :=
  powLinLogOverX_holds Interp.real Interp.real_lt_rat

theorem rule22_splitPowerLinearLogOverX_nondegenerate_complex : rule22_splitPowerLinearLogOverX_nondegenerate.Holds .complex :=
  powLinLogOverX_holds Interp.complex Interp.complex_lt_rat

/-- RUBI 3.1.4 #16 is the same statement as 3.1.5 #15. -/
theorem rule22_splitPowerLinearLogOverXMonomial_nondegenerate_real : rule22_splitPowerLinearLogOverXMonomial_nondegenerate.Holds .real := rule22_splitPowerLinearLogOverX_nondegenerate_real

theorem rule22_splitPowerLinearLogOverXMonomial_nondegenerate_complex : rule22_splitPowerLinearLogOverXMonomial_nondegenerate.Holds .complex := rule22_splitPowerLinearLogOverX_nondegenerate_complex

end
end OSR.Rubi.S3_1_4

namespace OSR.Rubi.S3_1_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule22_splitPowerLinearLogOverX_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22_splitPowerLinearLogOverX.conditions rule22_splitPowerLinearLogOverX.body
      rule22_splitPowerLinearLogOverX.result rule22_splitPowerLinearLogOverX.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule22_splitPowerLinearLogOverX, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  have H : P.powDefined (d + e * x) q := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hx : x ≠ 0 := by tauto
  simp only [L.dom_sub_one, L.pow_sub_one h0]
  refine ⟨by tauto, ?_⟩
  field_simp

theorem rule22_splitPowerLinearLogOverX_fractional_real : rule22_splitPowerLinearLogOverX.HoldsF .real := rule22_splitPowerLinearLogOverX_linear Laws.real

theorem rule22_splitPowerLinearLogOverX_fractional_complex : rule22_splitPowerLinearLogOverX.HoldsF .complex := rule22_splitPowerLinearLogOverX_linear Laws.complex

theorem rule22_splitPowerLinearLogOverXMonomial_fractional_real : rule22_splitPowerLinearLogOverXMonomial.HoldsF .real :=
  rule22_splitPowerLinearLogOverX_fractional_real

theorem rule22_splitPowerLinearLogOverXMonomial_fractional_complex : rule22_splitPowerLinearLogOverXMonomial.HoldsF .complex :=
  rule22_splitPowerLinearLogOverX_fractional_complex

end
end OSR.Rubi.S3_1_4
