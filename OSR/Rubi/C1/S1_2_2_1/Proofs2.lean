module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_1

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_2_2_1_r5 with NeQ[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_1_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 7))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9095
  description := "rubi_1_2_2_1_r5 with NeQ[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `(x Qᵖ)' + 2 p (2 a + b x²) Qᵖ⁻¹ = (4 p + 1) Qᵖ` for `Q = a + b x² + c x⁴`,
so `∫ Qᵖ` reduces to `∫ (2 a + b x²) Qᵖ⁻¹` for an integer `p ≥ 1`. -/
theorem quartPowReduce_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule4.conditions listRule4.body
      listRule4.result listRule4.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 0)) (by simp [listRule4])
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4, Defined, eval, hkp] at h
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hppos : 0 < p := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨(p - 1).toNat, by omega⟩
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((k : 𝕜) + 1 + -1) = some k := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((k : 𝕜) + 1 - 1) = some k := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hk0 : ¬ ((k : ℤ) < 0) := by omega
  have h4 : (4 * ((k : 𝕜) + 1) + 1) ≠ 0 := by
    have : (4 * ((k : 𝕜) + 1) + 1) = ((4 * k + 5 : ℕ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show 4 * k + 5 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hp, e1, e2, e3, e4, Toolkit.toInt_two I, Toolkit.toInt_four I, Toolkit.toInt_neg_one I,
        I.toInt?_cast, hk0, hk1]
  · exact Eventually.of_forall fun w => by
      simp [listRule4, Defined, eval, recEnv, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, Toolkit.toInt_four I, hp,
        e1, e2, e3, e4, I.toInt?_cast, hk0, hk1]
      exact h4
  · simp only [listRule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule4.integrals.map (·.1)) Φ "x" w)
        listRule4.result) = fun w =>
          w * (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ^ (k + 1) *
            (4 * ((k : 𝕜) + 1) + 1)⁻¹ +
          2 * ((k : 𝕜) + 1) * (4 * ((k : 𝕜) + 1) + 1)⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule4, eval, recEnv, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, Toolkit.toInt_four I, hp, e1, e2, e3, e4,
        I.toInt?_cast, z1]
      try ring_nf
      try simp
    rw [hfun]
    have hQd : HasDerivAt (fun w : 𝕜 => env "a" + env "b" * w ^ 2 + env "c" * w ^ 4)
        (env "b" * (2 * t) + env "c" * (4 * t ^ 3)) t := by
      have := (((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a")).add
        ((hasDerivAt_pow 4 t).const_mul (env "c"))
      convert this using 1 <;> first | rfl | (simp; ring) | ring
    have hP := hQd.pow (k + 1)
    simp only [Nat.add_sub_cancel] at hP
    refine ((((hasDerivAt_id' t).mul hP).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [listRule4, eval, Toolkit.toInt_two I, Toolkit.toInt_four I, hp, e1, e2, e3, e4, I.toInt?_cast, z1]
    have hI := mul_inv_cancel₀ h4
    linear_combination (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (k + 1) * hI

theorem listRule4_real : listRule4.Holds .real :=
  quartPowReduce_holds Interp.real Interp.real_lt_rat

theorem listRule4_complex : listRule4.Holds .complex :=
  quartPowReduce_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.1 #5** with `2 a (p + 1) (b² - 4 a c) ≠ 0`: the reduction of `(a + b x² + c x⁴)^p` for `p < -1`. -/
theorem rubi1221r5Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule30_nondegenerate.conditions rule30_nondegenerate.body rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rule30_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule30_nondegenerate.body →
      (q < 0 → (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [rule30_nondegenerate, Defined, eval, hkp, Toolkit.toInt_two, Toolkit.toInt_four] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkp1, Toolkit.toInt_two, Toolkit.toInt_four]
    exact fun h' => h (by omega)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule30_nondegenerate, Defined, eval, recEnv, hkp1, Toolkit.toInt_two, Toolkit.toInt_four, Toolkit.toInt_neg_one]
    first | (refine ⟨⟨fun h' => h (by omega), ?_⟩, ?_⟩ <;> simpa using hW) | (refine ⟨fun h' => h (by omega), ?_⟩; simpa using hW) | (refine ⟨fun h' => h (by omega), ?_, ?_⟩ <;> simpa using hW)
  · simp only [rule30_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" ^ 2 + -1 * 2 * env "a" * env "c" + 2 * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") +
        env "b" * env "c" * (4 * env "p" + 7) * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkp1, Toolkit.toInt_two, Toolkit.toInt_four]
      try ring
    have hEF : eval I (Function.update env "x" t) rule30_nondegenerate.body = (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q := by
      simp [rule30_nondegenerate, eval, hkp, Toolkit.toInt_two, Toolkit.toInt_four]
    set u := (2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu_def
    have hU : 2 * env "a" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * u = 1 := by
      rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule30_nondegenerate.integrals.map (·.1)) Φ "x" w) rule30_nondegenerate.result) =
        fun w => (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c") * w - env "b" * env "c" * w ^ 3) * u *
          (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ^ (q + 1) + u * Φ "I1" w := by
      funext w
      simp [rule30_nondegenerate, eval, recEnv, hkp1, Toolkit.toInt_two, Toolkit.toInt_four, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) (2 * env "b" * t + 4 * env "c" * t ^ 3) t := by
      have := (((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 4 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; ring)
    have hN : HasDerivAt (fun w => -(env "b" ^ 2 + -1 * 2 * env "a" * env "c") * w - env "b" * env "c" * w ^ 3)
        (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c") - 3 * env "b" * env "c" * t ^ 2) t := by
      have := ((hasDerivAt_id' t).const_mul (-(env "b" ^ 2 + -1 * 2 * env "a" * env "c"))).sub ((hasDerivAt_pow 3 t).const_mul (env "b" * env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; simp only [id])
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination Y * hU

theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real :=
  rubi1221r5Nondeg_holds Interp.real

theorem rule30_nondegenerate_complex : rule30_nondegenerate.Holds .complex :=
  rubi1221r5Nondeg_holds Interp.complex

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

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.1 #3: rewriting as the same integral. -/
theorem rubi1221r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions
      listRule3.body listRule3.result
      listRule3.integrals := by
  intro env hcs t hF
  simp [listRule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule3_fractional_real : listRule3.HoldsF .real :=
  rubi1221r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule3_fractional_complex : listRule3.HoldsF .complex :=
  rubi1221r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_2_1.rule30 _root_.OSR.Rubi.S1_2_2_1.rule3 _root_.OSR.Rubi.S1_2_2_1.rule10
  _root_.OSR.Rubi.S1_2_2_1.rule11
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #5: raising a negative half-integer exponent of `a + b x^2 + c x^4`. -/
theorem rubi1221r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
      rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hD, -, -, ⟨ha, hp⟩, -⟩ := hcs
  have hQ0 := K.ne_zero _ _ hF.self_of_nhds
  have hQ := hF.mono fun x h => K.defined_add_one h
  refine ⟨hQ, fun Φ h1 => ⟨⟨hQ, Or.inl ⟨⟨ha, hp⟩, hD⟩⟩, ?_⟩⟩
  have d1 := K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hQ.self_of_nhds
    ((((hasDerivAt_pow 2 t).const_mul b).const_add a).add ((hasDerivAt_pow 4 t).const_mul c))
  have d2 : HasDerivAt (fun v => v * (b ^ 2 + -(2 * a * c) + b * c * v ^ 2))
      (b ^ 2 + -(2 * a * c) + 3 * b * c * t ^ 2) t :=
    ((hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).const_mul (b * c)).const_add _)).congr_deriv
      (by push_cast; ring)
  have ha0 := ha
  refine (((d2.mul d1).mul_const _).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [K.pow_add_one p hQ0]
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = U
  generalize hs : b ^ 2 + -(4 * a * c) = s at *
  generalize hz : a + b * t ^ 2 + c * t ^ 4 = z at *
  field_simp
  push_cast
  subst hs hz
  ring

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
  rubi1221r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
  rubi1221r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_2_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_1.rule29_complex : OSR.Rubi.S1_2_2_1.rule29.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_1.listRule4) rfl []
    (by simp [OSR.Rubi.S1_2_2_1.rule29, OSR.Rubi.S1_2_2_1.listRule4]) (by simp)
    OSR.Rubi.S1_2_2_1.listRule4_complex

theorem OSR.Rubi.S1_2_2_1.rule29_real : OSR.Rubi.S1_2_2_1.rule29.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_1.listRule4) rfl []
    (by simp [OSR.Rubi.S1_2_2_1.rule29, OSR.Rubi.S1_2_2_1.listRule4]) (by simp)
    OSR.Rubi.S1_2_2_1.listRule4_real

theorem OSR.Rubi.S1_2_2_1.rule30_complex : OSR.Rubi.S1_2_2_1.rule30.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_1.rule30_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_1.rule30, OSR.Rubi.S1_2_2_1.rule30_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_1.rule30_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_1.rule30_fractional_complex : OSR.Rubi.S1_2_2_1.rule30.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_1.rule30_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_1.rule30, OSR.Rubi.S1_2_2_1.rule30_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_1.rule30_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_1.rule30_fractional_real : OSR.Rubi.S1_2_2_1.rule30.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_1.rule30_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_1.rule30, OSR.Rubi.S1_2_2_1.rule30_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_1.rule30_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_1.rule30_real : OSR.Rubi.S1_2_2_1.rule30.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_1.rule30_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_1.rule30, OSR.Rubi.S1_2_2_1.rule30_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_1.rule30])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_1.rule30_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule33_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hQ, hc0, -⟩ := hc
  obtain ⟨h1, h0⟩ := hF
  have hY := L.of_root_ne h1 h0
  have hQ1 := L.root_lt _ hQ
  have hQ2 := L.root_sq _ (L.root_of_pos _ hQ).1
  have hs : I.lt 0 (-1 * c) := by
    rw [neg_one_mul]
    exact L.lt_neg _ hc0
  have hS1 := L.root_lt _ hs
  have hS2 := L.root_sq _ (L.root_of_pos _ hs).1
  have hS3 := (L.root_of_pos _ hs).1
  have hQ3 := (L.root_of_pos _ hQ).1
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = Q at *
  generalize I.root (-1 * c) 2 = S at *
  have h2S : I.lt 0 (2 * S) := L.lt_mul _ _ (L.lt_ofNat 2) hS1
  have h4 : (b + Q + 2 * c * x ^ 2) * (-1 * b + Q + -1 * 2 * c * x ^ 2) =
      2 * S * (2 * S) * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination hQ2 - 4 * (a + b * x ^ 2 + c * x ^ 4) * hS2
  have hE := L.lt_mul _ _ h2S h2S
  have hE0 := (L.root_of_pos _ hE).2
  have h5 := L.scale_mul _ _ 2⁻¹ (.inr hE) hE0 (L.root_pow _ 2⁻¹ h1 hY)
  have h6 := L.root_of_half _ _ 1 h5 (by norm_num [← two_mul])
  obtain ⟨-, h7⟩ := L.root_scale _ _ hE h6
  rw [L.root_mul_self h2S] at h7
  rw [← h4] at h6 h7
  have h8 := L.root_conj (b + Q + 2 * c * x ^ 2) (-1 * b + Q + -1 * 2 * c * x ^ 2) Q Q hQ1 hQ1
    (by ring)
  obtain ⟨h9, h10⟩ := h8.1.1 h6
  rw [h8.2 h6] at h7
  have h11 := (L.root_of_pos _ h2S).2
  have h13 := (L.root_of_pos _ hS1).2
  have h12 := mul_ne_zero h11 h0
  rw [h7]
  exact ⟨⟨⟨⟨hQ3, h9⟩, hQ3, h10⟩, h12⟩, hS3, by field_simp⟩

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_linear NearLaws.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_linear NearLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule31_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hc0, hr, hq⟩ := hc
  have hs1 := L.root_sq _ hr
  generalize hqv : I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hf : (b * 2⁻¹ + -1 * q * 2⁻¹ + c * x ^ 2) * (b * 2⁻¹ + q * 2⁻¹ + c * x ^ 2) =
      c * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination -(4⁻¹ : 𝕜) * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero hc0 hF)
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + b * x ^ 2 + c * x ^ 4 = c⁻¹ * ((b * 2⁻¹ + -1 * q * 2⁻¹ + c * x ^ 2) *
      (b * 2⁻¹ + q * 2⁻¹ + c * x ^ 2)) := by
    rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 hF hqv hr
  generalize e1 : b * 2⁻¹ + -1 * q * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize e2 : b * 2⁻¹ + q * 2⁻¹ + c * x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_linear Laws.real

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_linear Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule32_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨⟨hc0, h1⟩, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * x ^ 2 + c * x ^ 4 = c * ((q + -1 * r * x + x ^ 2) * (q + r * x + x ^ 2)) := by
    linear_combination -e3 + x ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * c * q * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * x + x ^ 2 = D1 at *
  generalize e2 : q + r * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule32_fractional_real : rule32.HoldsF .real := rule32_linear Laws.real

theorem rule32_fractional_complex : rule32.HoldsF .complex := rule32_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction (derivative% rule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, ⟨k1, hi1⟩, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hp1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 2 * (k1 : 𝕜) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 + 1 ≠ 0)
  have hn2 : 4 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_reduction Laws.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_reduction Laws.complex

theorem listRule4_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule4.conditions listRule4.body listRule4.result
        listRule4.integrals := by
  refine L.reduction (derivative% listRule4) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, k1, hi1⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hp1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 2 * (k1 : 𝕜) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 + 1 ≠ 0)
  have hn2 : 4 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem listRule4_fractional_real : listRule4.HoldsF .real := listRule4_reduction Laws.real

theorem listRule4_fractional_complex : listRule4.HoldsF .complex := listRule4_reduction Laws.complex

end

end OSR.Rubi.S1_2_2_1
