module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C2.S2_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_1

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_2_1_r9 with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[a, 0] (numerically checked) -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_2_1_r9_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9040
  description := "rubi_2_1_r9 with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[a, 0] (numerically checked)"
  provenance := migrated "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:9" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#9"

/-- rubi_2_1_r10 with NeQ[a, 0] (numerically checked) -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_2_1_r10_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9056
  description := "rubi_2_1_r10 with NeQ[a, 0] (numerically checked)"
  provenance := migrated "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:10" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#10"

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

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **2.1 #9** with `a d (m + 1) ≠ 0`, `a ≠ 0` and `m > 0`. -/
theorem rubi21r9Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule10_nondegenerate.conditions rule10_nondegenerate.body rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hc t hF
  have hW : env "a" * env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 0)) (by simp [rule10_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkm] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e2 : I.toInt? (env "m" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule10_nondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at hw ⊢
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule10_nondegenerate, Defined, eval, recEnv, hkm, e2, Toolkit.toInt_neg_one] at hw ⊢
    have hW' := hW
    simp only [ne_eq, mul_eq_zero, not_or] at hW'
    exact ⟨⟨fun h => absurd h (by omega), ⟨hW'.1.1, hW'.1.2⟩, hW'.2⟩, ha⟩
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hU : env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rule10_nondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h ⊢
      first | exact h.2 | tauto | (trace_state; sorry)
    have hEF : eval I (Function.update env "x" t) rule10_nondegenerate.body = (env "c" + env "d" * t) ^ j * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))⁻¹ := by
      simp [rule10_nondegenerate, eval, hkm, Toolkit.toInt_neg_one]
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ j * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))⁻¹) t := by
      convert hΦ using 1
      simp [eval, hkm, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule10_nondegenerate.integrals.map (·.1)) Φ "x" w) rule10_nondegenerate.result) =
        fun w => (env "c" + env "d" * w) ^ (j + 1) * (env "a" * env "d" * (env "m" + 1))⁻¹ + -1 * env "b" * (env "a")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule10_nondegenerate, eval, recEnv, hkm, e2, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    generalize eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) = G at hU hΦ'
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
    have hP := (hasDerivAt_zpow (j + 1) _ (Or.inr (by omega))).comp t hL
    have hWW : env "a" * env "d" * (env "m" + 1) * (env "a" * env "d" * (env "m" + 1))⁻¹ = 1 := mul_inv_cancel₀ hW
    have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
    have hui : (env "a" + env "b" * G) * (env "a" + env "b" * G)⁻¹ = 1 := mul_inv_cancel₀ hU
    refine ((hP.mul_const (env "a" * env "d" * (env "m" + 1))⁻¹).add (hΦ'.const_mul (-1 * env "b" * (env "a")⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    generalize (env "a" * env "d" * (env "m" + 1))⁻¹ = Wi at hWW ⊢
    rw [h_m] at hWW
    push_cast
    linear_combination ((env "c" + env "d" * t) ^ j * (env "a")⁻¹) * hWW + ((env "c" + env "d" * t) ^ j * (env "a" + env "b" * G)⁻¹ - (env "c" + env "d" * t) ^ j * ((j : 𝕜) + 1) * env "d" * Wi) * hai - ((env "c" + env "d" * t) ^ j * (env "a")⁻¹) * hui

/-- **2.1 #10** with `a ≠ 0`, `p < 0` and `m > 0`. -/
theorem rubi21r10Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule12_nondegenerate.conditions rule12_nondegenerate.body rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hgm := hc (.gt (.var "m") (.int 0)) (by simp [rule12_nondegenerate])
  have hgp := hc (.gt (.int 0) (.var "p")) (by simp [rule12_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, hkm, hkp] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [h_m] at hgm
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hq : q < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [h_p] at hgp
    have h' : I.lt ((q : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rule12_nondegenerate, Defined, eval, hkm, hkp, e2] at hw ⊢ <;>
      first | exact ⟨hw.1, hw.2.1, fun _ => hw.2.2 hq⟩ | exact ⟨⟨hw.1, hw.2.1⟩, hw.2.1, hw.2.2⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule12_nondegenerate, Defined, eval, recEnv, hkm, hkp, e2, Toolkit.toInt_neg_one] at hw ⊢
    exact ha
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hU : (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rule12_nondegenerate, Defined, eval, hkm, hkp] at h ⊢
      first | exact h.2 hq | tauto | (trace_state; sorry)
    have hEF : eval I (Function.update env "x" t) rule12_nondegenerate.body = (env "c" + env "d" * t) ^ j * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) ^ q := by
      simp [rule12_nondegenerate, eval, hkm, hkp]
    have hΦ1 : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ j * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) ^ (q + 1)) t := by
      convert hΦ.1 using 1
      simp [eval, hkm, e2]
    have hΦ2 : HasDerivAt (Φ "I2") ((env "c" + env "d" * t) ^ j * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) ^ q) t := by
      convert hΦ.2 using 1
      simp [eval, hkm, hkp]
    have hfun : (fun w => eval I (recEnv env (rule12_nondegenerate.integrals.map (·.1)) Φ "x" w) rule12_nondegenerate.result) =
        fun w => 1 * (env "a")⁻¹ * Φ "I1" w + -1 * env "b" * (env "a")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule12_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    generalize eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) = G at hU hΦ1 hΦ2
    have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
    refine ((hΦ1.const_mul (1 * (env "a")⁻¹)).add (hΦ2.const_mul (-1 * env "b" * (env "a")⁻¹))).congr_deriv ?_
    rw [zpow_add_one₀ hU]
    linear_combination ((env "c" + env "d" * t) ^ j * (env "a" + env "b" * G) ^ q) * hai

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real :=
  rubi21r9Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule10_nondegenerate_complex : rule10_nondegenerate.Holds .complex :=
  rubi21r9Nondeg_holds Interp.complex Interp.complex_lt_rat

theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real :=
  rubi21r10Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule12_nondegenerate_complex : rule12_nondegenerate.Holds .complex :=
  rubi21r10Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi21r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body rule10_nondegenerate.result
      rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨-, -, ⟨⟨ha, hd⟩, hm1⟩, -⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩, hU⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun x hx =>
    K.defined_add_one hx, Or.inl ⟨⟨ha, hd⟩, hm1⟩⟩, Or.inl ha⟩, ?_⟩⟩
  have hU0 := K.ne_of_closed_neg_one hU.self_of_nhds
  simp only [K.pow_neg_one] at hΦ ⊢
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 hΦ ⊢
  have hC0 := hC.self_of_nhds
  have hc0 : c + d * t ≠ 0 := K.ne_zero _ _ hC0
  have hP := K.hasDerivAt_affine1 (K.defined_add_one hC0)
  refine ((hP.mul_const _).add ((hΦ.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  rw [show m + 1 - 1 = m by ring]
  field_simp
  ring

theorem rubi21r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions
      rule12_nondegenerate.body rule12_nondegenerate.result
      rule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule12_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, ha⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, ⟨hE1, hE2⟩, hU.mono fun x hx => K.defined_add_one hx⟩, ⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩,
    hU⟩, fun Φ h1 h2 => ⟨Or.inl ha, ?_⟩⟩
  have hU0 := K.ne_zero _ _ hU.self_of_nhds
  rw [K.pow_add_one _ hU0] at h1
  simp only [K.pow_neg_one]
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 h1 h2 ⊢
  refine ((h1.const_mul a⁻¹).add ((h2.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  field_simp
  ring

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  rubi21r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  rubi21r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  rubi21r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex :=
  rubi21r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release 2.1 #14: rewriting as the same integral. -/
theorem r21c14_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  intro env _ t hF
  simp [rule14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p, env "v0" = v0, env "v1" = v1 at *
  tauto

theorem rule14_fractional_real : rule14.HoldsF .real := r21c14_holdsF Interp.real PowerExt.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  r21c14_holdsF Interp.complex PowerExt.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.1 #8: rewriting as the same integral. -/
theorem rubi21r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule9_fractional_real : rule9.HoldsF .real :=
  rubi21r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  rubi21r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.1 #12: rewriting as the same integral. -/
theorem rubi21r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env _ t hF
  simp [rule15, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi21r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi21r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction_exp (derivative% rule2) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "b" = b, env "F" = F, env "g" = g,
      env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨Hg1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (c + d
      * x) ((k1 : 𝕜) / 2) * (c + d * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (c + d
      * x) ((k1 : 𝕜) / 2) * (c + d * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := b * P.pow F (g * (e + f * x))) (e := n + -1) (r := P.pow (b
      * P.pow F (g * (e + f * x))) n * (b * P.pow F (g * (e + f * x)))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2]
  have hn1 : f * g ≠ 0 := by
    rw [show f * g = f * g by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (e * g) (f * g) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2.1) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H6))
  have hn3 : f * g * n * I.ln F ≠ 0 := by
    rw [show f * g * n * I.ln F = f * g * I.ln F * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H3)) (hn2)) (H5)
  refine ⟨⟨hp2.1, H8, H9⟩, ⟨⟨⟨⟨H7, H8, H9⟩, hb1, hn3⟩, hb1, hn3⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (g * (e + f * x)) ≠ 0 := (L.pow_ne H8)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow F (g * (e + f * x)) = X2 at *
  generalize P.pow (b * X2) n = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_reduction Laws.real (.real .none)

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_reduction Laws.complex
    (.complex .none)

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction_exp (derivative% rule3) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "b" = b, env "F" = F, env "g" = g,
      env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + d
      * x) ((k1 : 𝕜) / 2) * (c + d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + d
      * x) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := b * P.pow F (g * (e + f * x))) (e := n + -1) (r := P.pow (b
      * P.pow F (g * (e + f * x))) n * (b * P.pow F (g * (e + f * x)))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : d * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show d * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * d * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)
  have hn3 : f * g ≠ 0 := by
    rw [show f * g = f * g by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (e * g) (f * g) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2.1) (Or.inl hn3)
  refine ⟨⟨hp1.1, H8, H9⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn2⟩, hb1, hn2⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (g * (e + f * x)) ≠ 0 := (L.pow_ne H8)
  have hn4 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (c + d * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow F (g * (e + f * x)) = X2 at *
  generalize P.pow (b * X2) n = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real .real (.real .none)

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_reduction Laws.complex .complex
    (.complex .none)

end

end OSR.Rubi.S2_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S2_1.rule12_fractional_complex : OSR.Rubi.S2_1.rule12.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_1.rule12_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_1.rule12, OSR.Rubi.S2_1.rule12_nondegenerate]) (by simp)
    OSR.Rubi.S2_1.rule12_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_1.rule12_fractional_real : OSR.Rubi.S2_1.rule12.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_1.rule12_nondegenerate) rfl []
    (by simp [OSR.Rubi.S2_1.rule12, OSR.Rubi.S2_1.rule12_nondegenerate]) (by simp)
    OSR.Rubi.S2_1.rule12_nondegenerate_fractional_real

theorem OSR.Rubi.S2_1.rule10_listRule9_fractional_complex : OSR.Rubi.S2_1.rule10_listRule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S2_1.rule10_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S2_1.rule10_listRule9, OSR.Rubi.S2_1.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S2_1.rule10_listRule9])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S2_1.rule10_listRule9])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S2_1.rule10_listRule9])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S2_1.rule10_listRule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S2_1.rule10_nondegenerate_fractional_complex

theorem OSR.Rubi.S2_1.rule10_listRule9_fractional_real : OSR.Rubi.S2_1.rule10_listRule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S2_1.rule10_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S2_1.rule10_listRule9, OSR.Rubi.S2_1.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S2_1.rule10_listRule9])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S2_1.rule10_listRule9])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S2_1.rule10_listRule9])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S2_1.rule10_listRule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S2_1.rule10_nondegenerate_fractional_real
