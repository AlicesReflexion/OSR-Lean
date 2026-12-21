module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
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
public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.C1.S1_2_3_1.Stated
public import OSR.Rubi.C1.S1_2_3_6.Stated
public import OSR.Rubi.C1.S1_3_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.IntegrationRec38
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_1

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at n = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1131r3_counterexample_real and rubi1131r3_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule1_counterexample_real : ¬ rule1.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule1.conditions rule1.body rule1.result
  refine not_antiderivHoldsUnder (fun s => if s = "n" then -1 else 0) (1 : ℝ) (by simp [rule1, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule1, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ?_
  intro h
  simp [rule1, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at n = -1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1131r3_counterexample_real and rubi1131r3_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule1_counterexample_complex : ¬ rule1.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule1.conditions rule1.body rule1.result
  refine not_antiderivHoldsUnder (fun s => if s = "n" then -1 else 0) (1 : ℂ) (by simp [rule1, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule1, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg, Toolkit.integrationRec13_ivm6, hw] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ?_
  intro h
  simp [rule1, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.1 #3 when a ≠ 0 -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_1_r3_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:3"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 7060
  description := "RUBI 1.1.3.1 #3 when a ≠ 0"
  provenance := S1_1.Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.1 #3** with `a ≠ 0`. -/
theorem rubi1131r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
      rule1_nondegenerate.result := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
    (.var "p")) (.int 1)) (.int 0)) (by simp [rule1_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec38_toInt?_neg_one] at heq
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj0 : (j : 𝕜) ≠ 0 := hn ▸ heq.1
  have hqj : ((q : 𝕜) + 1) * j = -1 := by
    have h2 := heq.2
    rw [hn, hp] at h2
    field_simp at h2
    linear_combination h2
  have hD : ∀ w, Defined I (Function.update env "x" w) rule1_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (j < 0 → w ≠ 0) → (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rule1_nondegenerate.result := by
    intro w h1 h2
    simp [rule1_nondegenerate, Defined, eval, hkn, hkp1, Toolkit.integrationRec38_toInt?_neg_one, ha]
    exact ⟨fun h => h1 h, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule1_nondegenerate.result =
        w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ := by
      intro w
      simp [rule1_nondegenerate, eval, hkn, hkp1, Toolkit.integrationRec38_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) rule1_nondegenerate.body =
        (env "a" + env "b" * t ^ j) ^ q := by
      simp [rule1_nondegenerate, eval, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule1_nondegenerate.result) =
        fun w => w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ from funext hE]
    have hj : j ≠ 0 := fun h => hj0 (by rw [h]; simp)
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.integrationRec38_zpow_succ_of _ _ hx1, sub_add_cancel]
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j)
        (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((hasDerivAt_id' t).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu)
      hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.integrationRec38_zpow_succ_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ ha]
    linear_combination (V * env "b" * T * t) * hqj

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real :=
  rubi1131r3Nondeg_holds Interp.real

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex :=
  rubi1131r3Nondeg_holds Interp.complex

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

/-- 1.1.3.1 #12 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule5_fractional_counterexample_real : ¬rule5.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesH_rec_integral_defined rule5 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [rule5, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule5, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
        S1.thirds, S1.defs_more, S1.more_vals])
  real_defined [rule5, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

/-- 1.1.3.1 #24 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule29_fractional_counterexample_real : ¬rule29.HoldsF .real := by
  intro h
  have hΦ := S1.section1StatedCounterexamplesH_rec_integral_defined rule29 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [rule29, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule29, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
        S1.thirds, S1.defs_more, S1.more_vals])
  real_defined [rule29, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.1 #6: rewriting as the same integral. -/
theorem rubi1131r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi1131r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi1131r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_3_1.rule1 _root_.OSR.Rubi.S1_2_2_3.listRule7
  _root_.OSR.Rubi.S1_2_2_3.listRule8
  _root_.OSR.Rubi.S1_2_3_1.rule5 _root_.OSR.Rubi.S1_1_3_7.rule50 _root_.OSR.Rubi.S1_1_3_7.rule51
  _root_.OSR.Rubi.S1_3_1.rule12 _root_.OSR.Rubi.S1_1_3_8.rule32 _root_.OSR.Rubi.S1_1_3_8.rule33
  _root_.OSR.Rubi.S1_2_3_6.rule3 _root_.OSR.Rubi.S1_2_3_6.rule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.1 #3: the integral of `(a + b x^n)^p` has one term when `1 / n + p + 1 = 0`. -/
theorem rubi1131r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body
      rule1_nondegenerate.result := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, h1⟩, ha⟩ := hcs
  obtain ⟨hN, hA⟩ := hF
  have hn0 := K.ne_of_closed_neg_one hn
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, hAi⟩, Or.inl ha⟩, ?_⟩
  refine (((hasDerivAt_id' t).mul (K.hasDerivAt_binomial hN0 hAi.self_of_nhds)).mul_const
    _).congr_deriv ?_
  rw [K.pow_add_one p hA0]
  have h2 : 1 + (p + 1) * n = 0 := by
    have : n * n⁻¹ = 1 := mul_inv_cancel₀ hn0
    linear_combination n * h1 - this
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = X at *
  have key : a + b * X + (p + 1) * b * n * X = a := by linear_combination b * X * h2
  trans U * (a + b * X + (p + 1) * b * n * X) / a
  · generalize a + b * X = z at hA0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi1131r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi1131r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_3_1
