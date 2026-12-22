module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_3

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r17 with non-degeneracy conditions (numerically checked) -/
def rule9_listRule17Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r17_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10004
  description := "RUBI 7.3.1 #17"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#17"

/-- integration.rubi_7_3_1_r18 with non-degeneracy conditions (numerically checked) -/
def rule10_listRule18Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r18_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15200
  description := "RUBI 7.3.1 #18"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:18" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#18"

/-- integration.rubi_7_3_1_r9 with non-degeneracy conditions (numerically checked) -/
def rule1_listRule9Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r9_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10027
  description := "RUBI 7.3.1 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#9"

/-- integration.rubi_7_3_3_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_listRule1_nondegenerate : CRule where
  id := "integration.rubi_7_3_3_r1_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10033
  description := "RUBI 7.3.3 #1"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m#1"

/-- integration.rubi_7_3_3_r10 with non-degeneracy conditions (numerically checked) -/
def rule10_listRule10_nondegenerate : CRule where
  id := "integration.rubi_7_3_3_r10_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15410
  description := "RUBI 7.3.3 #10"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m#10"

/-- integration.rubi_7_3_3_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_listRule9_nondegenerate : CRule where
  id := "integration.rubi_7_3_3_r9_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10102
  description := "RUBI 7.3.3 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m#9"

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule9_listRule17Section7_3_1_nondegenerate_real : rule9_listRule17Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule9_listRule17Section7_3_1_nondegenerate.conditions rule9_listRule17Section7_3_1_nondegenerate.body
    rule9_listRule17Section7_3_1_nondegenerate.result rule9_listRule17Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))
      (by simp [rule9_listRule17Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_listRule17Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule9_listRule17Section7_3_1_nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule9_listRule17Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
    tauto
  have hden : ∀ w, -1 < env "c" * w → env "c" * w < 1 → 1 - env "c" ^ 2 * w ^ 2 ≠ 0 := by
    intro w h1 h2
    have := Toolkit.one_sub_sq_ne_zero_of_mem h1 h2
    rwa [mul_pow] at this
  obtain ⟨hk0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_listRule17Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hD := hden w hb.2.1 hb.2.2
    simp [Defined, eval, Interp.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    refine ⟨fun h => hb.1 (by omega), fun h0 => hD (by linear_combination h0)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule9_listRule17Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, he, hq1, hb.2.1, hb.2.2]
    intro h
    exact hb.1 (by omega)
  · simp only [rule9_listRule17Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "d" + env "e" * t) ^ (k + 1) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule9_listRule17Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule9_listRule17Section7_3_1_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" *
          Real.artanh (env "c" * w)) * (env "e" * (env "q" + 1))⁻¹ +
          -(env "b" * env "c") * (env "e" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rule9_listRule17Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule9_listRule17Section7_3_1_nondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rule9_listRule17Section7_3_1_nondegenerate, eval, Interp.real, hkq]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine (((hP.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1, mul_pow]
    have hD := hden t hc1 hc2
    generalize (env "d" + env "e" * t) ^ k = P
    generalize Real.artanh (env "c" * t) = T
    field_simp
    ring

theorem rule9_listRule9_nondegenerate_real : rule9_listRule9_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule9_listRule9_nondegenerate.conditions rule9_listRule9_nondegenerate.body
    rule9_listRule9_nondegenerate.result rule9_listRule9_nondegenerate.integrals
  exact rule9_listRule17Section7_3_1_nondegenerate_real

theorem rule10_listRule18Section7_3_1_nondegenerate_real : rule10_listRule18Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule10_listRule18Section7_3_1_nondegenerate.conditions rule10_listRule18Section7_3_1_nondegenerate.body
    rule10_listRule18Section7_3_1_nondegenerate.result rule10_listRule18Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))
      (by simp [rule10_listRule18Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_listRule18Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule10_listRule18Section7_3_1_nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule10_listRule18Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, Toolkit.intValue_real_neg_one] at h
    tauto
  have hden : ∀ w, w ≠ 0 → env "c" ≠ 0 → -1 < w⁻¹ * (env "c")⁻¹ → w⁻¹ * (env "c")⁻¹ < 1 →
      1 - env "c" ^ 2 * w ^ 2 ≠ 0 := by
    intro w hw hcz h1 h2
    have hcw : env "c" * w ≠ 0 := mul_ne_zero hcz hw
    have hy2 : (w⁻¹ * (env "c")⁻¹) ^ 2 < 1 := by nlinarith
    have hm : (env "c" * w) ^ 2 * (w⁻¹ * (env "c")⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, ← mul_inv_rev, mul_inv_cancel₀ hcw, one_pow]
    have hgt : 1 < (env "c" * w) ^ 2 := by nlinarith [sq_nonneg (w⁻¹ * (env "c")⁻¹)]
    rw [mul_pow] at hgt
    linarith
  obtain ⟨hk0, ⟨hcz, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have hinv : (env "c" * t)⁻¹ = t⁻¹ * (env "c")⁻¹ := mul_inv_rev _ _
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [hinv]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [hinv]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10_listRule18Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hD := hden w hb.2.1.2 hb.2.1.1 hb.2.2.1 hb.2.2.2
    simp [Defined, eval, Interp.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    refine ⟨fun h => hb.1 (by omega), fun h0 => hD (by linear_combination h0)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule10_listRule18Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, he, hq1,
      hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
    intro h
    exact hb.1 (by omega)
  · simp only [rule10_listRule18Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "d" + env "e" * t) ^ (k + 1) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule10_listRule18Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule10_listRule18Section7_3_1_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" *
          Real.artanh (env "c" * w)⁻¹) * (env "e" * (env "q" + 1))⁻¹ +
          -(env "b" * env "c") * (env "e" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rule10_listRule18Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule10_listRule18Section7_3_1_nondegenerate.body =
        (env "d" + env "e" * t) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      simp [rule10_listRule18Section7_3_1_nondegenerate, eval, Interp.real, hkq, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
      (((hasDerivAt_id' t).const_mul (env "c")).inv hct)).const_mul (env "b")).const_add (env "a")
    refine (((hP.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.inv_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1]
    have hD := hden t ht0 hcz hc1 hc2
    have hD2 : 1 - (env "c" * t) ^ 2 ≠ 0 := by rwa [mul_pow]
    have key : (1 - ((env "c" * t)⁻¹) ^ 2)⁻¹ * (-(env "c" * 1) / (env "c" * t) ^ 2) =
        env "c" * (1 - env "c" ^ 2 * t ^ 2)⁻¹ := by
      have h3 : 1 - ((env "c" * t)⁻¹) ^ 2 = -(1 - (env "c" * t) ^ 2) / (env "c" * t) ^ 2 := by
        field_simp
        ring
      rw [h3, ← mul_pow]
      field_simp
    rw [key]
    generalize (env "d" + env "e" * t) ^ k = P
    generalize Real.artanh (env "c" * t)⁻¹ = T
    field_simp
    ring

theorem rule10_listRule10_nondegenerate_real : rule10_listRule10_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule10_listRule10_nondegenerate.conditions rule10_listRule10_nondegenerate.body
    rule10_listRule10_nondegenerate.result rule10_listRule10_nondegenerate.integrals
  exact rule10_listRule18Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule1_listRule9Section7_3_1_nondegenerate_real : rule1_listRule9Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_listRule9Section7_3_1_nondegenerate.conditions rule1_listRule9Section7_3_1_nondegenerate.body
    rule1_listRule9Section7_3_1_nondegenerate.result rule1_listRule9Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rule1_listRule9Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule1_listRule9Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hrel : env "c" ^ 2 * env "d" ^ 2 = env "e" ^ 2 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))
      (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rule1_listRule9Section7_3_1_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hd : env "d" ≠ 0 := by
    intro h; apply he
    have : env "e" ^ 2 = 0 := by rw [← hrel, h]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_listRule9Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  -- `1 + e x / d > 0` where `|c x| < 1`, since `(e/d)^2 = c^2`
  have hlin : ∀ w : ℝ, -1 < env "c" * w → env "c" * w < 1 →
      0 < 1 + env "e" * w * (env "d")⁻¹ := by
    intro w h1 h2
    have hsq : (env "e" * w * (env "d")⁻¹) ^ 2 = (env "c" * w) ^ 2 := by
      field_simp
      linear_combination w ^ 2 * hrel.symm
    have hab : |env "e" * w * (env "d")⁻¹| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, hsq, sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
    have := (abs_lt.mp hab).1
    linarith
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_listRule9Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule1_listRule9Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hL0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_listRule9Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨-, hw1, hw2⟩ := hD w hw
    have hq := S7_3.one_sub_sq_mul_ne hw1 hw2
    have hl := hlin w hw1 hw2
    simp [Defined, eval, Interp.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2, hl, hl.ne', hd,
      sub_eq_add_neg] at hq ⊢
    exact hq
  · filter_upwards [hF] with w hw
    obtain ⟨-, hw1, hw2⟩ := hD w hw
    have hl := hlin w hw1 hw2
    simp [rule1_listRule9Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, hkp, Toolkit.intValue_real_neg_one, he, hd, hk0, hw1, hw2,
      hl, hl.ne']
  · simp only [rule1_listRule9Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          Real.log (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule1_listRule9Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_listRule9Section7_3_1_nondegenerate.result) =
        fun w => -(env "a" + env "b" * Real.artanh (env "c" * w)) ^ k *
            Real.log (2 * (1 + env "e" * w * (env "d")⁻¹)⁻¹) * (env "e")⁻¹ +
          env "b" * env "c" * env "p" * (env "e")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule1_listRule9Section7_3_1_nondegenerate, eval, recEnv, Interp.real, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule1_listRule9Section7_3_1_nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (env "d" + env "e" * t)⁻¹ := by
      simp [rule1_listRule9Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hl := hlin t h1 h2
    have hA := ((S7_3.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hU : HasDerivAt (fun w => 1 + env "e" * w * (env "d")⁻¹) (env "e" * (env "d")⁻¹) t := by
      have := (((hasDerivAt_id' t).const_mul (env "e")).mul_const (env "d")⁻¹).const_add 1
      simpa using this
    have hLg := ((hU.inv hl.ne').const_mul 2).log
      (by positivity : (2 : ℝ) * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ≠ 0)
    refine (((hQ.neg.mul hLg).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.inv_apply, Function.comp_apply]
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hkr]
    have hD' := S7_3.one_sub_sq_mul_ne h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    have hl' : env "d" + env "e" * t ≠ 0 := hL0
    have hl'' : 1 + env "e" * t * (env "d")⁻¹ ≠ 0 := hl.ne'
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R1
    generalize Real.log (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) = L
    field_simp
    ring

theorem rule1_listRule1_nondegenerate_real : rule1_listRule1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_listRule1_nondegenerate.conditions rule1_listRule1_nondegenerate.body
    rule1_listRule1_nondegenerate.result rule1_listRule1_nondegenerate.integrals
  exact rule1_listRule9Section7_3_1_nondegenerate_real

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #17: raising `q` by 1. -/
theorem rubi731r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule9_listRule17Section7_3_1_nondegenerate.conditions
      rule9_listRule17Section7_3_1_nondegenerate.body rule9_listRule17Section7_3_1_nondegenerate.result
      rule9_listRule17Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_listRule17Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule9_listRule17Section7_3_1_nondegenerate_fractional_real : rule9_listRule17Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule9_listRule17Section7_3_1_nondegenerate_fractional_complex : rule9_listRule17Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #18: raising `q` by 1. -/
theorem rubi731r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule10_listRule18Section7_3_1_nondegenerate.conditions
      rule10_listRule18Section7_3_1_nondegenerate.body rule10_listRule18Section7_3_1_nondegenerate.result
      rule10_listRule18Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_listRule18Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_of_closed_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule10_listRule18Section7_3_1_nondegenerate_fractional_real : rule10_listRule18Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule10_listRule18Section7_3_1_nondegenerate_fractional_complex : rule10_listRule18Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.3 #9: raising `q` by 1. -/
theorem rubi733r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule9_listRule9_nondegenerate.conditions
      rule9_listRule9_nondegenerate.body rule9_listRule9_nondegenerate.result
      rule9_listRule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_listRule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule9_listRule9_nondegenerate_fractional_real : rule9_listRule9_nondegenerate.HoldsF .real :=
  rubi733r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule9_listRule9_nondegenerate_fractional_complex : rule9_listRule9_nondegenerate.HoldsF .complex :=
  rubi733r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.3 #10: raising `q` by 1. -/
theorem rubi733r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule10_listRule10_nondegenerate.conditions
      rule10_listRule10_nondegenerate.body rule10_listRule10_nondegenerate.result
      rule10_listRule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_listRule10_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_of_closed_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (d + e * t) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule10_listRule10_nondegenerate_fractional_real : rule10_listRule10_nondegenerate.HoldsF .real :=
  rubi733r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule10_listRule10_nondegenerate_fractional_complex : rule10_listRule10_nondegenerate.HoldsF .complex :=
  rubi733r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.3 #17: rewriting as another integral. -/
theorem rubi733r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (-(c * W3) ^ 2) = 1 + (-(c ^ 2 * W3 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W3 ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rubi733r17_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi733r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.3 #18: rewriting as another integral. -/
theorem rubi733r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule20.conditions
      rule20.body rule20.result
      rule20.integrals := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdi h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (-(c * W3)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W3 ^ 2))) * (-((c * W3) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W3 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W3 ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz7 : a + b * z1 = z7 at *
  field_simp

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rubi733r18_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rubi733r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.3 #19: rewriting as the same integral. -/
theorem rubi733r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env _ t hF
  simp [rule21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rubi733r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rubi733r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.3 #20: rewriting as the same integral. -/
theorem rubi733r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env _ t hF
  simp [rule22, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rubi733r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  rubi733r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  have hz1 : (d + e * x) ^ (k2 + 1) = (d + e * x) ^ k2 * (d + e
      * x) := zpow_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜) + 1) (r := (d + e * x) ^ k2 * (d + e
      * x)) (k2 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hz2 : (a + I.fn .arctanh (c * x) * b) ^ (k1 - 1) = (a + I.fn .arctanh (c * x) * b) ^ k1
      * (a + I.fn .arctanh (c * x)
      * b)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜) + -1) (r := (a + I.fn .arctanh (c * x) * b) ^ k1
      * (a + I.fn .arctanh (c * x) * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, hz2])
  have hp6 := L.int_pow (v := a + b * I.fn .arctanh (c * x)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.fn .arctanh (c * x) * b) ^ k1 * (a + I.fn .arctanh (c * x)
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(c * x) - 1) * h)
  have hn3 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(c * x) + 1) * h)
  have hn4 : 1 + -1 * c ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : e * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) + 1) = e * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H3) (hn5)
  refine ⟨⟨⟨H8, hp6.1⟩, hp3.1, hn4⟩, ⟨⟨⟨⟨hp3.1, H8, hp2.1⟩, hn6⟩, hn6⟩,
      fun _ => FnDeriv.arctanh ic H8 rfl⟩, ?_⟩
  have hn7 : a + I.fn .arctanh (c * x) * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn9 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  rw [show 1 + -1 * c ^ 2 * x ^ 2 = 1 + -(c * x) ^ 2 by ring]
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize (d + e * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + -(c * x) ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_reduction Laws.real .real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex .complex

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  have hz1 : (d + e * x) ^ (k2 + 1) = (d + e * x) ^ k2 * (d + e
      * x) := zpow_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜) + 1) (r := (d + e * x) ^ k2 * (d + e
      * x)) (k2 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hz2 : (a + I.fn .arctanh (c * x)⁻¹ * b) ^ (k1 - 1) = (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k1 * (a + I.fn .arctanh (c * x)⁻¹
      * b)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k1 : 𝕜) + -1) (r := (a + I.fn .arctanh (c * x)⁻¹ * b) ^ k1
      * (a + I.fn .arctanh (c * x)⁻¹ * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, hz2])
  have hp6 := L.int_pow (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.fn .arctanh (c * x)⁻¹ * b) ^ k1 * (a + I.fn .arctanh (c * x)⁻¹
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : x ≠ 0 := fun h => H8 (by linear_combination c * h)
  have hn2 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn4 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : 1 + -1 * c ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn4)
  have hn6 : (k2 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : e * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) + 1) = e * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H3) (hn6)
  refine ⟨⟨⟨⟨H8, H9⟩, hp6.1⟩, hp3.1, hn5⟩, ⟨⟨⟨⟨hp3.1, ⟨H8, H9⟩, hp2.1⟩, hn7⟩, hn7⟩,
      fun _ => FnDeriv.arctanh ic H9 rfl⟩, ?_⟩
  have hn8 : a + I.fn .arctanh (c * x)⁻¹ * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn9 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn2) (hn4)) (mul_ne_zero (pow_ne_zero _ H6) (pow_ne_zero _ hn3))
  have hn10 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize (d + e * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) + 1 = D3 at *
  generalize eD4 : 1 + -1 * c ^ 2 * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_reduction Laws.real .real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex .complex

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : P.pow x n * c - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * c) - 1) * h)
  have hn2 : P.pow x n * c + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * c) + 1) * h)
  have hn3 : 1 + -1 * c ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n
        * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(c * P.pow x n) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * P.pow x n) ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn7 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = 1 + -(c * P.pow x n) ^ 2 by ring]
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (c * X2) = X3 at *
  generalize eD1 : 1 + -(c * X2) ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_reduction Laws.real .real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_reduction Laws.complex .complex

theorem rule17_listRule15_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule17_listRule15.conditions rule17_listRule15.body
        rule17_listRule15.result rule17_listRule15.integrals := by
  refine L.reduction (derivative% rule17_listRule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17_listRule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : P.pow x n * c - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * c) - 1) * h)
  have hn2 : P.pow x n * c + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * c) + 1) * h)
  have hn3 : 1 + -1 * c ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n
        * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(c * P.pow x n) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * P.pow x n) ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn7 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = 1 + -(c * P.pow x n) ^ 2 by ring]
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (c * X2) = X3 at *
  generalize eD1 : 1 + -(c * X2) ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule17_listRule15_fractional_real : rule17_listRule15.HoldsF .real :=
    rule17_listRule15_reduction Laws.real .real

theorem rule17_listRule15_fractional_complex : rule17_listRule15.HoldsF .complex :=
    rule17_listRule15_reduction Laws.complex .complex

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn1 : P.pow x n * c - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (c * P.pow x n)⁻¹ ^ 2 = (P.pow x n * c - 1) * ((P.pow x n
        * c + 1) / (P.pow x n ^ 2 * c ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn2 : P.pow x n * c + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (c * P.pow x n)⁻¹ ^ 2 = (P.pow x n * c + 1) * ((P.pow x n
        * c - 1) / (P.pow x n ^ 2 * c ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn3 : 1 + -1 * c ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n
        * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(c * P.pow x n)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * P.pow x n)⁻¹ ^ 2 = ((P.pow x n * c - 1) * (P.pow x n
        * c + 1)) / (P.pow x n ^ 2 * c ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn2)) (mul_ne_zero (pow_ne_zero _ (L.pow_ne H8))
        (pow_ne_zero _ H5))
  have hn7 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (c * X2)⁻¹ = X3 at *
  generalize eD1 : 1 + -(c * X2)⁻¹ ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : 1 + -1 * c ^ 2 * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_reduction Laws.real .real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_reduction Laws.complex .complex

theorem rule18_listRule16_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule18_listRule16.conditions rule18_listRule16.body
        rule18_listRule16.result rule18_listRule16.integrals := by
  refine L.reduction (derivative% rule18_listRule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18_listRule16, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn1 : P.pow x n * c - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (c * P.pow x n)⁻¹ ^ 2 = (P.pow x n * c - 1) * ((P.pow x n
        * c + 1) / (P.pow x n ^ 2 * c ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn2 : P.pow x n * c + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (c * P.pow x n)⁻¹ ^ 2 = (P.pow x n * c + 1) * ((P.pow x n
        * c - 1) / (P.pow x n ^ 2 * c ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn3 : 1 + -1 * c ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * c - 1) * (P.pow x n
        * c + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H10 rfl⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(c * P.pow x n)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * P.pow x n)⁻¹ ^ 2 = ((P.pow x n * c - 1) * (P.pow x n
        * c + 1)) / (P.pow x n ^ 2 * c ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn2)) (mul_ne_zero (pow_ne_zero _ (L.pow_ne H8))
        (pow_ne_zero _ H5))
  have hn7 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (c * X2)⁻¹ = X3 at *
  generalize eD1 : 1 + -(c * X2)⁻¹ ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : 1 + -1 * c ^ 2 * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule18_listRule16_fractional_real : rule18_listRule16.HoldsF .real :=
    rule18_listRule16_reduction Laws.real .real

theorem rule18_listRule16_fractional_complex : rule18_listRule16.HoldsF .complex :=
    rule18_listRule16_reduction Laws.complex .complex

end

end OSR.Rubi.S7_3_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_fractional_complex : OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1, OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_fractional_real : OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1, OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_real : OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1, OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_fractional_complex : OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1, OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_fractional_real : OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1, OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_real : OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1, OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1_real : OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1, OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_3.rule1_listRule1_real : OSR.Rubi.S7_3_3.rule1_listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_3.rule1_listRule1, OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_3.rule1_listRule9Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_3.rule10_listRule10_fractional_complex : OSR.Rubi.S7_3_3.rule10_listRule10.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule10_listRule10, OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_3.rule10_listRule10_fractional_real : OSR.Rubi.S7_3_3.rule10_listRule10.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule10_listRule10, OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_3.rule10_listRule10_real : OSR.Rubi.S7_3_3.rule10_listRule10.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule10_listRule10, OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule10_listRule10])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_3.rule10_listRule18Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_3.rule9_listRule9_fractional_complex : OSR.Rubi.S7_3_3.rule9_listRule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule9_listRule9, OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_3.rule9_listRule9_fractional_real : OSR.Rubi.S7_3_3.rule9_listRule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule9_listRule9, OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_3.rule9_listRule9_real : OSR.Rubi.S7_3_3.rule9_listRule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_3.rule9_listRule9, OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_3.rule9_listRule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_3.rule9_listRule17Section7_3_1_nondegenerate_real
