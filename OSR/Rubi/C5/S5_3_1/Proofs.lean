module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseTangent
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_1

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:Interp K) (E:String → K)

theorem cotStmt (I:Interp K) : AntiderivRecHolds I "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  apply Toolkit.recursive
  intro env _ w
  exact Toolkit.powRel I _ _ (Toolkit.addRel I _ _ (Toolkit.mulRel I _ _ (Toolkit.atanRel I _)))

theorem rule6_real : rule6.Holds .real := cotStmt _

theorem rule6_complex : rule6.Holds .complex := cotStmt _

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_1_r5 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_5_3_1_r5_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0)]
  priority := 15627
  description := "RUBI 5.3.1 #5"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result rule5_nondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hneg : env "n" < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpos : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq _ _).1 hkn
  have hk1 : 1 < k := by
    have : (1 : ℝ) < k := hp ▸ hpos
    exact_mod_cast this
  have hn0 : n < 0 := by rw [hn] at hneg; exact_mod_cast hneg
  have hk0 : ¬ k < 0 := by omega
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_nondegenerate.body → w ≠ 0 := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkp, hkn, hk0, hn0] at h
    tauto
  have hEq : ∀ w, eval Interp.real (Function.update env "x" w) rule5_nondegenerate.body =
      eval Interp.real (Function.update env "x" w) (rule5_nondegenerate.integrals.head!.2) := by
    intro w
    simp [rule5_nondegenerate, eval, Interp.real, hkp, hkn, ivn, Toolkit.intValue_real_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkp, hkn, hk0, hn0] at hw
    simp [Defined, eval, Interp.real, hkp, ivn, Toolkit.intValue_real_neg_one, hk0, hw0, hcz, zpow_ne_zero n hw0]
  · filter_upwards with w
    simp [rule5_nondegenerate, Defined]
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule5_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule5_nondegenerate.result) = Φ "I1" := by
      funext w
      simp [rule5_nondegenerate, eval, recEnv]
    rw [hfun]
    convert hΦ using 1
    simpa [rule5_nondegenerate] using hEq t

theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result rule5_nondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hneg : (env "n").re < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    exact h.2
  have hpos : 1 < (env "p").re := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    exact h.2
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkp, hkn] at h
  have hp : env "p" = (k : ℂ) := (intValue?_eq _ _).1 hkp
  have hn : env "n" = (n : ℂ) := (intValue?_eq _ _).1 hkn
  have hk1 : 1 < k := by
    rw [hp] at hpos
    have : (1 : ℝ) < k := by simpa using hpos
    exact_mod_cast this
  have hn0 : n < 0 := by
    rw [hn] at hneg
    have : (n : ℝ) < 0 := by simpa using hneg
    exact_mod_cast this
  have hk0 : ¬ k < 0 := by omega
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule5_nondegenerate.body → w ≠ 0 :=
      by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkp, hkn, hk0, hn0] at h
    tauto
  have hEq : ∀ w, eval Interp.complex (Function.update env "x" w) rule5_nondegenerate.body =
      eval Interp.complex (Function.update env "x" w) (rule5_nondegenerate.integrals.head!.2) := by
    intro w
    simp [rule5_nondegenerate, eval, Interp.complex, hkp, hkn, ivn, Toolkit.intValue_complex_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rule5_nondegenerate, Defined, eval, Interp.complex, hkp, hkn, hk0, hn0] at hw
    simp [Defined, eval, Interp.complex, hkp, ivn, Toolkit.intValue_complex_neg_one, hk0, hw0, hcz, zpow_ne_zero n hw0]
    tauto
  · filter_upwards with w
    simp [rule5_nondegenerate, Defined]
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule5_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule5_nondegenerate.result) = Φ "I1" := by
      funext w
      simp [rule5_nondegenerate, eval, recEnv]
    rw [hfun]
    convert hΦ using 1
    simpa [rule5_nondegenerate] using hEq t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.1 #7: rewriting as the same integral. -/
theorem rubi531r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule9_fractional_real : rule9.HoldsF .real :=
  rubi531r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  rubi531r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.1 #8: rewriting as the same integral. -/
theorem rubi531r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions
      rule10.body rule10.result
      rule10.integrals := by
  intro env _ t hF
  simp [rule10, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule10_fractional_real : rule10.HoldsF .real :=
  rubi531r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  rubi531r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S5_3_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_3_1.rule5_complex : OSR.Rubi.S5_3_1.rule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S5_3_1.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_3_1.rule5, OSR.Rubi.S5_3_1.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S5_3_1.rule5_nondegenerate_complex

theorem OSR.Rubi.S5_3_1.rule5_real : OSR.Rubi.S5_3_1.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_3_1.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_3_1.rule5, OSR.Rubi.S5_3_1.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S5_3_1.rule5_nondegenerate_real
