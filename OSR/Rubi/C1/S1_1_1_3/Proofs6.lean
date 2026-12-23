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
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec115_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec115_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_1_1_3_r53 with NeQ[Power[f, 2], 0]; GtQ[m, 0]; GtQ[n, 0] -/
def listRule53_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r53_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.app2 .add (.var "m") (.var "n")),
    .gt (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .ne (.pow (.var "f") (.int 2)) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int 0)]
  priority := 9331
  description := "rubi_1_1_1_3_r53 with NeQ[Power[f, 2], 0]; GtQ[m, 0]; GtQ[n, 0]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:53" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#53"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1113r53Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule53_nondegenerate.conditions listRule53_nondegenerate.body listRule53_nondegenerate.result listRule53_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have heq0 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)) (by simp [listRule53_nondegenerate])
  simp [Cond.Holds, Defined, eval] at heq0
  have heq : 2 * env "b" * env "d" * env "e" - env "f" * (env "b" * env "c" + env "a" * env "d") = 0 := by
    linear_combination heq0
  have gm := hc (.gt (.var "m") (.int 0)) (by simp [listRule53_nondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [listRule53_nondegenerate])
  have hA := hc (.ne (.pow (.var "f") (.int 2)) (.int 0)) (by simp [listRule53_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hf0 : env "f" ≠ 0 := by
    intro h0; apply hA; simp [h0]
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule53_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [listRule53_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by push_cast; simpa using gn)
  have em : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have en : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have en' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule53_nondegenerate.body → (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [listRule53_nondegenerate, Defined, eval, hk_m, hk_n, hk0, hj0, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    first | exact h | exact h.2 | exact h.2.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule53_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have h1 := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em, em', en, en', hk1, hj1, Toolkit.toInt_two, Toolkit.toInt_neg_one, h1]
  · exact Eventually.of_forall fun w => by
      simp [listRule53_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hf0]
  · simp only [listRule53_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hE0 := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t) ^ (k - 1) * (env "c" + env "d" * t) ^ (j - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, em, em', en, en']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t) ^ (k - 1) * (env "c" + env "d" * t) ^ (j - 1) * ((env "e" + env "f" * t) ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, em, em', en, en', Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) listRule53_nondegenerate.body = (env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) ^ j * ((env "e" + env "f" * t) ^ 2)⁻¹ := by
      simp [listRule53_nondegenerate, eval, hk_m, hk_n, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule53_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule53_nondegenerate.result) =
        fun w => env "b" * env "d" * (env "f" ^ 2)⁻¹ * Φ "I1" w + (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f") * (env "f" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule53_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have key : env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) = env "b" * env "d" * (env "e" + env "f" * t) ^ 2 + (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f") := by
      linear_combination (-(env "e" + env "f" * t)) * heq
    rw [show (env "a" + env "b" * t) ^ k = (env "a" + env "b" * t) ^ (k - 1) * (env "a" + env "b" * t) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel],
      show (env "c" + env "d" * t) ^ j = (env "c" + env "d" * t) ^ (j - 1) * (env "c" + env "d" * t) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "a" + env "b" * t) ^ (k - 1) = Ak at key ⊢
    generalize (env "c" + env "d" * t) ^ (j - 1) = Cj at key ⊢
    field_simp
    first | linear_combination (Ak * Cj) * key | linear_combination (-(Ak * Cj)) * key | (trace_state; sorry)

theorem listRule53_nondegenerate_real : listRule53_nondegenerate.Holds .real := rubi1113r53Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule53_nondegenerate_complex : listRule53_nondegenerate.Holds .complex := rubi1113r53Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem linLinMonoPow_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule50.conditions listRule50.body listRule50.result listRule50.integrals := by
  intro env hc t hF
  have hE := (hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (.int 0)) (by simp [listRule50])).2.2
  simp [eval] at hE
  have hnm := (hc (.eq (.var "n") (.var "m")) (by simp [listRule50])).2.2
  simp [eval] at hnm
  have key : ∀ w : 𝕜, env "a" * env "c" + env "b" * env "d" * w ^ 2 =
      (env "a" + env "b" * w) * (env "c" + env "d" * w) := fun w => by
    linear_combination (-w) * hE
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule50, Defined, eval, hkm, hnm] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule50, Defined, eval, hkp] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule50, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule50, Defined, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hnm, key w, not_or, hkm, hkp] at hw ⊢
    tauto
  · exact Eventually.of_forall fun _ => by simp [listRule50, Defined, recEnv]
  · simp only [listRule50, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule50.integrals.map (·.1)) Φ "x" w)
        listRule50.result) = Φ "I1" := by
      funext w; simp [listRule50, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule50, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hnm, key t, hkm, mul_zpow]

theorem listRule50_real : listRule50.Holds .real := linLinMonoPow_holds Interp.real

theorem listRule50_complex : listRule50.Holds .complex := linLinMonoPow_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

/-- 1.1.1.3 #49 fails over `ℝ` at `m = -3`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule49_fractional_counterexample_real : ¬listRule49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined listRule49 h
    (by simp [listRule49, List.lookup])
    (fun s => if s = "m" then -3 else 1)
    (by real_defined [listRule49, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule49, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational,
        Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
  real_defined [listRule49, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational,
    Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #52: rewriting as the same integral. -/
theorem rubi1113r52_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule52.conditions
      listRule52.body listRule52.result
      listRule52.integrals := by
  intro env hcs t hF
  simp [listRule52, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule52_fractional_real : listRule52.HoldsF .real :=
  rubi1113r52_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule52_fractional_complex : listRule52.HoldsF .complex :=
  rubi1113r52_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `u^m` is defined and `m - n = k` is an integer, `u^n` is defined and
`u^m = u^n u^(m - n)`. -/
theorem split_pow {u m n : ℝ} {k : ℤ} (hk : m + -n = k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, m = j) :
    (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, n = j) ∧ u ^ m = u ^ n * u ^ (m + -n) := by
  rcases h with hu | ⟨hu, j, rfl⟩
  · exact ⟨Or.inl hu, by rw [← Real.rpow_add hu, show n + (m + -n) = m by ring]⟩
  have hn : n = ((j - k : ℤ) : ℝ) := by push_cast; linarith
  refine ⟨Or.inr ⟨hu, j - k, hn⟩, ?_⟩
  rw [hk, hn, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← zpow_add₀ hu]
  congr 1
  ring

/-- 1.1.1.3 #60: `(a + b x)^m = (a + b x)^n (a + b x)^(m-n)` where `m - n` is a positive integer.
-/
theorem listRule60_fractional_real : listRule60.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule60.conditions
    listRule60.body listRule60.result
      listRule60.integrals
  intro env hcs t hF
  simp [listRule60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "m" = m, env "f" = f at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff] at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  obtain ⟨⟨hA, hC⟩, hF⟩ := hF
  refine ⟨⟨⟨⟨hA.mono fun x h => (split_pow hk h).1, hC⟩, hF⟩,
    hA.mono fun x h => Or.inr ⟨Toolkit.base_ne_zero_of_powDefined h, k, hk⟩⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [(split_pow hk hA.self_of_nhds).2]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.decrement _root_.OSR.Toolkit.Statements.linearParts_affine _root_.OSR.Toolkit.Statements.raised
  _root_.OSR.Toolkit.Statements.linearParts_pair _root_.OSR.Toolkit.Statements.inverse _root_.OSR.Toolkit.Statements.primitive _root_.OSR.Toolkit.Statements.slope
  _root_.OSR.Toolkit.Statements.linearParts_residual _root_.OSR.Toolkit.Statements.linearParts_coeff _root_.OSR.Rubi.S1_1_1_3.listRule30_parts _root_.OSR.Toolkit.Statements.linearSplit_rest
  _root_.OSR.Toolkit.Statements.result _root_.OSR.Toolkit.Statements.residuals _root_.OSR.Toolkit.Statements.three _root_.OSR.Toolkit.Statements.lowerMiddle
  _root_.OSR.Rubi.S1_1_1_3.lowerFirst _root_.OSR.Toolkit.Statements.numerator
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #53: one division step by `(e + f x)^2`. -/
theorem rubi1113r53Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule53_nondegenerate.conditions
      listRule53_nondegenerate.body
      listRule53_nondegenerate.result listRule53_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule53_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hrel, hf, -, -⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE2 := K.ne_of_closed_neg_one hD.self_of_nhds
  have hE0 : e + f * t ≠ 0 := fun h => hE2 (by simp [h])
  have hf0 : f ≠ 0 := fun h => hf (by simp [h])
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d * (f ^ 2)⁻¹)).add
    (h2.const_mul ((b * e + -(a * f)) * (d * e + -(c * f)) * (f ^ 2)⁻¹)) using 1
  rw [K.pow_eq (-1) hA0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  linear_combination (-U * V * (e + f * t)) * hrel

theorem listRule53_nondegenerate_fractional_real : listRule53_nondegenerate.HoldsF .real :=
  rubi1113r53Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule53_nondegenerate_fractional_complex : listRule53_nondegenerate.HoldsF .complex :=
  rubi1113r53Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem listRule69_fractional_real : CRule.HoldsF listRule69 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem listRule69_fractional_complex : CRule.HoldsF listRule69 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_1_1_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule54_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule54.conditions listRule54.body listRule54.result listRule54.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule54, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -n - (k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : f ^ (k1 - 1) = f ^ k1
      * f⁻¹ := zpow_shift (n := k1) H5 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := f) (e := (k1 : 𝕜) + -1 * 1) (r := f ^ k1 * f⁻¹) (k1 - 1) (H5)
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x) := hz2
  have hp4 := L.shift (v := c + d * x) (e := (-n - (k1 : 𝕜)) + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (((c + d * x) ^ k1)⁻¹ * (c + d * x))) (-1) (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : f ^ (1 - k1) = (f ^ k1)⁻¹
      * f := zpow_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := f) (e := -1 * (k1 : 𝕜) + 1) (r := (f ^ k1)⁻¹ * f) (1 - k1) (H5)
      (by push_cast; ring) (hz3)
  have hp6 := L.int_pow (v := c + d * x) (e := -1 * (k1 : 𝕜) + 1) (r := ((c + d * x) ^ k1)⁻¹
      * (c + d * x)) (1 - k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H6, hp4.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7)))⟩, ⟨⟨H6, hp1.1⟩, hp4.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7)))⟩, ⟨hp5.1, hp6.1⟩, ⟨hp3.1, hp1.1⟩, mul_ne_zero ((zpow_ne_zero k1 H3)) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp3.1, (zpow_ne_zero k1 H3)⟩, hp2.1⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - (k1 : 𝕜)) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule54_fractional_real : listRule54.HoldsF .real := listRule54_linear Laws.real

theorem listRule54_fractional_complex : listRule54.HoldsF .complex := listRule54_linear Laws.complex

theorem listRule55_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule55.conditions listRule55.body listRule55.result listRule55.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule55, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -n - (k1 : 𝕜) - 1 := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : d ^ (-k1 - 1) = (d ^ k1)⁻¹
      * d⁻¹ := zpow_shift (n := k1) H3 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := d) (e := (-n - (k1 : 𝕜) - 1) + n) (r := (d ^ k1)⁻¹
      * d⁻¹) (-k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hp4 := L.shift (v := a + b * x) (e := (-n - (k1 : 𝕜) - 1) + -1 * 1) (r := P.pow (a + b
      * x) (-n - (k1 : 𝕜) - 1) * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹ := hz2
  have hp5 := L.shift (v := c + d * x) (e := -n - (k1 : 𝕜) - 1) (r := (P.pow (c + d * x) n)⁻¹
      * (((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹)) (-1) (-k1 - 1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := c + d * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((c + d * x) ^ k1)⁻¹
      * (c + d * x)⁻¹) (-k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hp7 := L.int_pow (v := d) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := (d ^ k1)⁻¹
      * d⁻¹) (-k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  refine ⟨⟨⟨hp4.1, hp5.1,
      mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) (inv_ne_zero ((L.pow.ne_zero _ _ H7))))⟩, ⟨⟨hp4.1, hp1.1⟩, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) (inv_ne_zero ((L.pow.ne_zero _ _ H7))))⟩, hp6.1, ⟨hp7.1, hp3.1⟩, hp1.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))⟩, ⟨hp2.1, hp3.1⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - (k1 : 𝕜) - 1) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule55_fractional_real : listRule55.HoldsF .real := listRule55_linear Laws.real

theorem listRule55_fractional_complex : listRule55.HoldsF .complex := listRule55_linear Laws.complex

/-- RUBI 1.1.1.3 #58, with c f - d e ≠ 0. -/
def listRule58_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r58_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f"]
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]
  priority := 200242
  description := "RUBI 1.1.1.3 #58"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:58" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#58"

theorem listRule58_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule58_nondegenerate.conditions listRule58_nondegenerate.body listRule58_nondegenerate.result listRule58_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule58_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hp1 := L.int_pow (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H6)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hp2 := L.int_pow (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H7, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))) (H9)⟩, ⟨H7, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H9⟩, ⟨⟨hp1.1, hp2.1, (zpow_ne_zero k1 H5)⟩, hp2.1, (zpow_ne_zero k1 H5)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H8)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule58_nondegenerate_fractional_real : listRule58_nondegenerate.HoldsF .real := listRule58_nondegenerate_linear Laws.real

theorem listRule58_nondegenerate_fractional_complex : listRule58_nondegenerate.HoldsF .complex := listRule58_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `listRule59` where the denominators of the result are not zero. -/
def listRule59_nondegenerate : CRule := {listRule59 with
  id := listRule59.id ++ "_nondegenerate"
  conditions := listRule59.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0)]}

theorem listRule59_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule59_nondegenerate.conditions listRule59_nondegenerate.body
        listRule59_nondegenerate.result listRule59_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule59_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule59_nondegenerate, listRule59, List.cons_append, List.nil_append, Conds,
    CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : n + p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1)
        * (a * d - b * c) * (a * f - b * e) * (n + p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : -n - p + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn7 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p + (k1 : 𝕜) - 2) = X3 at *
  generalize eD1 : -n - p + (k1 : 𝕜) - 2 + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem listRule59_nondegenerate_fractional_real : listRule59_nondegenerate.HoldsF .real :=
    listRule59_nondegenerate_reduction Laws.real

theorem listRule59_nondegenerate_fractional_complex : listRule59_nondegenerate.HoldsF .complex :=
    listRule59_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule50_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P) (U : Unscale I P)
    (Q : OppositeProd I P) :
    AntiderivRecHoldsF I P "x" listRule50.conditions listRule50.body listRule50.result
        listRule50.integrals := by
  refine L.reduction (derivative% listRule50) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule50, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, rfl, hb1, hb2⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hm1 : PowerIs P (a * c + b * d * x ^ 2) n (P.pow (a + b * x) n * P.pow (c + d * x) n) :=
      Q.linear L S U hq1 hb1 hb2 H2 H3
  have hp1 := L.shift (v := a * c + b * d * x ^ 2) (e := n) (r := P.pow (a + b * x) n * P.pow
      (c + d * x) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨hp1.1, H4⟩

theorem listRule50_fractional_real : listRule50.HoldsF .real :=
    listRule50_reduction Laws.real .real .real .real

theorem listRule50_fractional_complex : listRule50.HoldsF .complex :=
    listRule50_reduction Laws.complex .complex .complex .complex

end

end OSR.Rubi.S1_1_1_3
