module

public import Mathlib.Analysis.Real.Pi.Bounds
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
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: rules that split into two integrals -/

namespace OSR.Rubi.S4_7_9
section
open OSR OSR.Calculus

/-- `rule10` with RUBI's own conditions, for integer exponents. -/
def rule10_nondegenerate : CRule where
  id := "integration.sin_power_over_cos_binomial_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 3010
  description := "sinⁿ u/(a + b cos u) = sinⁿ⁻² u (1/a - cos u/b) when a² = b²"
  provenance := Toolkit.Statements.Helpers.integrationRec20_migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:10" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#10"

/-- `rule9` with RUBI's own conditions, for integer exponents. -/
def rule9_nondegenerate : CRule where
  id := "integration.cos_power_over_sin_binomial_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 3000
  description := "cosⁿ u/(a + b sin u) = cosⁿ⁻² u (1/a - sin u/b) when a² = b²"
  provenance := Toolkit.Statements.Helpers.integrationRec20_migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:9" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#9"

end
end OSR.Rubi.S4_7_9

namespace OSR.Rubi.S4_7_9
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #9.** -/
theorem cosPowOverSin_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hP : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.var "n") (.int 1)) (by simp [rule9_nondegenerate])
  have heq := hc (.eq (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, hkn] at h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, hkm] at h
  have hn1 : 1 < n := Toolkit.int_gt hlt hkn 1 (by simpa [Cond.Holds, Defined, eval] using hgt.2.2)
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = (j : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at heq
    linear_combination heq
  have hn2 : I.toInt? (env "n" + -2) = some (j : ℤ) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule9_nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        env "a" + env "b" * I.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, hkn, hkm, Toolkit.toInt_neg_one] at h
    exact ⟨by tauto, by tauto⟩
  have hab0 : env "a" ≠ 0 ∧ env "b" ≠ 0 := by
    obtain ⟨-, hd⟩ := hD t hF.self_of_nhds
    constructor
    · intro ha
      have hb : env "b" = 0 := by
        have : env "b" ^ 2 = 0 := by rw [← hab, ha]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      exact hd (by rw [ha, hb]; ring)
    · intro hb
      have ha : env "a" = 0 := by
        have : env "a" ^ 2 = 0 := by rw [hab, hb]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      exact hd (by rw [ha, hb]; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, -⟩ := hD w hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hkm] <;>
      exact ⟨hm0, j, hn2, fun h => absurd h (by omega)⟩
  · exact Eventually.of_forall fun _ => by
      simp [rule9_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, hab0.1, hab0.2]
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule9_nondegenerate.integrals.map (·.1)) Φ "x" w)
        rule9_nondegenerate.result) = fun w =>
          1 * env "a" ^ (-1 : ℤ) * Φ "I1" w + -1 * 1 * env "b" ^ (-1 : ℤ) * Φ "I2" w := by
      funext w
      simp [rule9_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨-, hd⟩ := hD t hF.self_of_nhds
    simp [rule9_nondegenerate, eval, hkm, hkn, hn2, Toolkit.toInt_neg_one]
    have := Toolkit.quot_core (P := (env "e" + env "f" * t) ^ m) j hab0.1 hab0.2 hd hab
      (hP (env "c" + env "d" * t))
    rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring]
    simp only [zpow_natCast]
    rw [← this]
    ring

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real :=
  cosPowOverSin_holds Interp.real Interp.real_lt_rat fun u => Real.sin_sq_add_cos_sq u

theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex :=
  cosPowOverSin_holds Interp.complex Interp.complex_lt_rat fun u => Complex.sin_sq_add_cos_sq u

/-- **4.7.9 #10.** -/
theorem sinPowOverCos_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hP : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    AntiderivRecHolds I "x" rule10_nondegenerate.conditions rule10_nondegenerate.body rule10_nondegenerate.result
      rule10_nondegenerate.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.var "n") (.int 1)) (by simp [rule10_nondegenerate])
  have heq := hc (.eq (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule10_nondegenerate])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkn] at h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkm] at h
  have hn1 : 1 < n := Toolkit.int_gt hlt hkn 1 (by simpa [Cond.Holds, Defined, eval] using hgt.2.2)
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = (j : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at heq
    linear_combination heq
  have hn2 : I.toInt? (env "n" + -2) = some (j : ℤ) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule10_nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        env "a" + env "b" * I.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule10_nondegenerate, Defined, eval, hkn, hkm, Toolkit.toInt_neg_one] at h
    exact ⟨by tauto, by tauto⟩
  have hab0 : env "a" ≠ 0 ∧ env "b" ≠ 0 := by
    obtain ⟨-, hd⟩ := hD t hF.self_of_nhds
    constructor
    · intro ha
      have hb : env "b" = 0 := by
        have : env "b" ^ 2 = 0 := by rw [← hab, ha]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      exact hd (by rw [ha, hb]; ring)
    · intro hb
      have ha : env "a" = 0 := by
        have : env "a" ^ 2 = 0 := by rw [hab, hb]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      exact hd (by rw [ha, hb]; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, -⟩ := hD w hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hkm] <;>
      exact ⟨hm0, j, hn2, fun h => absurd h (by omega)⟩
  · exact Eventually.of_forall fun _ => by
      simp [rule10_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, hab0.1, hab0.2]
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule10_nondegenerate.integrals.map (·.1)) Φ "x" w)
        rule10_nondegenerate.result) = fun w =>
          1 * env "a" ^ (-1 : ℤ) * Φ "I1" w + -1 * 1 * env "b" ^ (-1 : ℤ) * Φ "I2" w := by
      funext w
      simp [rule10_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨-, hd⟩ := hD t hF.self_of_nhds
    simp [rule10_nondegenerate, eval, hkm, hkn, hn2, Toolkit.toInt_neg_one]
    have := Toolkit.quot_core (P := (env "e" + env "f" * t) ^ m) j hab0.1 hab0.2 hd hab
      (by rw [add_comm]; exact hP (env "c" + env "d" * t))
    rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring]
    simp only [zpow_natCast]
    rw [← this]
    ring

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real :=
  sinPowOverCos_holds Interp.real Interp.real_lt_rat fun u => Real.sin_sq_add_cos_sq u

theorem rule10_nondegenerate_complex : rule10_nondegenerate.Holds .complex :=
  sinPowOverCos_holds Interp.complex Interp.complex_lt_rat fun u => Complex.sin_sq_add_cos_sq u

end
end OSR.Rubi.S4_7_9

namespace OSR.Rubi.S4_7_9
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body
      rule9.result rule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  have H : P.powDefined (I.cos (c + d * x)) n := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : a + b * I.sin (c + d * x) ≠ 0 := by tauto
  have ha : a ≠ 0 := by
    rintro rfl
    have : b = 0 := by simpa using hc
    simp [this] at hB
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (by simpa using hc)
  have hs := L.fn.sq (c + d * x)
  simp only [L.dom_sub_ofNat, L.pow_sub_ofNat h0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.sin (c + d * x) = S at *
  generalize P.pow (I.cos (c + d * x)) n = V at *
  generalize I.cos (c + d * x) = C at *
  generalize P.pow (e + f * x) m = W at *
  field_simp
  linear_combination -(W * V * a * b) * hs - W * V * S * hc

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_linear Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_linear Laws.complex

theorem rule10_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body
      rule10.result rule10.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  have H : P.powDefined (I.sin (c + d * x)) n := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : a + b * I.cos (c + d * x) ≠ 0 := by tauto
  have ha : a ≠ 0 := by
    rintro rfl
    have : b = 0 := by simpa using hc
    simp [this] at hB
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (by simpa using hc)
  have hs := L.fn.sq (c + d * x)
  simp only [L.dom_sub_ofNat, L.pow_sub_ofNat h0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.cos (c + d * x) = S at *
  generalize P.pow (I.sin (c + d * x)) n = V at *
  generalize I.sin (c + d * x) = C at *
  generalize P.pow (e + f * x) m = W at *
  field_simp
  linear_combination -(W * V * a * b) * hs - W * V * S * hc

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_linear Laws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_linear Laws.complex

end
end OSR.Rubi.S4_7_9
