module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus
public import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_4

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_2_4_r31 with non-degeneracy conditions (numerically checked) -/
def rule33_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r31_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)]
  priority := 18327
  description := "RUBI 1.2.2.4 #31"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:31" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#31"

/-- integration.rubi_1_2_2_4_r32 with non-degeneracy conditions (numerically checked) -/
def rule34_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r32_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "p", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)]
  priority := 18314
  description := "RUBI 1.2.2.4 #32"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:32" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#32"

/-- integration.rubi_1_2_2_4_r33 with non-degeneracy conditions (numerically checked) -/
def rule35_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r33_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18346
  description := "RUBI 1.2.2.4 #33"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:33" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#33"

/-- integration.rubi_1_2_2_4_r34 with non-degeneracy conditions (numerically checked) -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r34_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "p", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18304
  description := "RUBI 1.2.2.4 #34"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:34" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#34"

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

set_option maxHeartbeats 1000000 in
theorem rule35_nondegenerate_real : rule35_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule35_nondegenerate.conditions rule35_nondegenerate.body
    rule35_nondegenerate.result rule35_nondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, ivl3, ivl4,
        ivl5] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule35_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule35_nondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule35_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule35_nondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule35_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule35_nondegenerate, Defined, eval, recEnv, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn0 hn4_0 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m + 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        ((((env "a" * env "e") * (env "m" + 1)) +
        ((((-1) * env "b") * env "d") * ((env "m" + (2 * env "p")) + 3))) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emm2, Toolkit.intValue_real_two, ivl4, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule35_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule35_nondegenerate.result) =
            fun w => (((env "d" * ((env "f" * w)) ^ (m + 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "f") * (env "m" + 1)))⁻¹) +
            (1 * (((env "a" * (env "f") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule35_nondegenerate, eval, recEnv, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule35_nondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rule35_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "f") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule35_nondegenerate_complex : rule35_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule35_nondegenerate.conditions rule35_nondegenerate.body
    rule35_nondegenerate.result rule35_nondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, ivl3, ivl4,
        ivl5] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule35_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule35_nondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval,
      h0] at hc4
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval,
      h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval,
      h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule35_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule35_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule35_nondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule35_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule35_nondegenerate, Defined, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn0 hn4_0 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m + 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        ((((env "a" * env "e") * (env "m" + 1)) +
        ((((-1) * env "b") * env "d") * ((env "m" + (2 * env "p")) + 3))) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule35_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule35_nondegenerate.result) =
            fun w => (((env "d" * ((env "f" * w)) ^ (m + 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "f") * (env "m" + 1)))⁻¹) +
            (1 * (((env "a" * (env "f") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule35_nondegenerate, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule35_nondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rule35_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "f") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule36_nondegenerate_real : rule36_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule36_nondegenerate.conditions rule36_nondegenerate.body
    rule36_nondegenerate.result rule36_nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule36_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule36_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule36_nondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule36_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule36_nondegenerate, Defined, eval, recEnv, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn3_0 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m + 2) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + 1)) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emm2, Toolkit.intValue_real_two, ivl4, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule36_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule36_nondegenerate.result) =
            fun w => (((env "d" * ((env "f" * w)) ^ (m + 1)) *
            ((env "a" + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "f") * (env "m" + 1)))⁻¹) +
            (1 * (((env "a" * (env "f") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule36_nondegenerate, eval, recEnv, Interp.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule36_nondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rule36_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "f") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb0 (by omega)
      · subst hm0
        exact absurd hb0 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 4))) ^ k =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 2 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule36_nondegenerate_complex : rule36_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule36_nondegenerate.conditions rule36_nondegenerate.body
    rule36_nondegenerate.result rule36_nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule36_nondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule36_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule36_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule36_nondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule36_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule36_nondegenerate, Defined, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn3_0 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rule36_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m + 2) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + 1)) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule36_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule36_nondegenerate.result) =
            fun w => (((env "d" * ((env "f" * w)) ^ (m + 1)) *
            ((env "a" + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "f") * (env "m" + 1)))⁻¹) +
            (1 * (((env "a" * (env "f") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule36_nondegenerate, eval, recEnv, Interp.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule36_nondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rule36_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "f") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb0 (by omega)
      · subst hm0
        exact absurd hb0 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 4))) ^ k =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 2 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule33_nondegenerate_real : rule33_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
    rule33_nondegenerate.result rule33_nondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn2 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule33_nondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn5_0 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc5
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rule33_nondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule33_nondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule33_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule33_nondegenerate, Defined, eval, recEnv, Interp.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn0 hn2 hn5_0 hn5_1 ⊢
    try tauto
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        ((((env "b" * env "e") * ((env "m" + (2 * env "p")) + 1)) +
        ((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule33_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule33_nondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule33_nondegenerate, eval, recEnv, Interp.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule33_nondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rule33_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn2c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn2
    have hn5_1c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℝ) + ((k : ℤ) : ℝ) * 4 + 3 ≠ 0 :=
            fun h0 => hn2c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule33_nondegenerate_complex : rule33_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
    rule33_nondegenerate.result rule33_nondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn2 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule33_nondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rule33_nondegenerate])
  have hn5_0 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc5
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rule33_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule33_nondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule33_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule33_nondegenerate, Defined, eval, recEnv, Interp.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn0 hn2 hn5_0 hn5_1 ⊢
    try tauto
  · simp only [rule33_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        ((((env "b" * env "e") * ((env "m" + (2 * env "p")) + 1)) +
        ((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule33_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule33_nondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule33_nondegenerate, eval, recEnv, Interp.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule33_nondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rule33_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn2c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn2
    have hn5_1c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℂ) + ((k : ℤ) : ℂ) * 4 + 3 ≠ 0 :=
            fun h0 => hn2c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule34_nondegenerate_real : rule34_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
    rule34_nondegenerate.result rule34_nondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have hn1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule34_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rule34_nondegenerate])
  have hn4_0 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc4
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rule34_nondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule34_nondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule34_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule34_nondegenerate, Defined, eval, recEnv, Interp.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn1 hn4_0 hn4_1 ⊢
    try tauto
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule34_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule34_nondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            ((env "a" + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule34_nondegenerate, eval, recEnv, Interp.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule34_nondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rule34_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn1c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn1
    have hn4_1c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn4_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb0 (by omega)
      · subst hm0
        exact absurd hb0 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 4))) ^ k =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 2 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℝ) + ((k : ℤ) : ℝ) * 4 + 3 ≠ 0 :=
            fun h0 => hn1c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rule34_nondegenerate_complex : rule34_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
    rule34_nondegenerate.result rule34_nondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have hn1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rule34_nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rule34_nondegenerate])
  have hn4_0 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc4
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rule34_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule34_nondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rule34_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule34_nondegenerate, Defined, eval, recEnv, Interp.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn1 hn4_0 hn4_1 ⊢
    try tauto
  · simp only [rule34_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule34_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule34_nondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            ((env "a" + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule34_nondegenerate, eval, recEnv, Interp.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule34_nondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rule34_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn1c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn1
    have hn4_1c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn4_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb0 (by omega)
      · subst hm0
        exact absurd hb0 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 4))) ^ k =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 1 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 2 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 3 :=
            by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℂ) + ((k : ℤ) : ℂ) * 4 + 3 ≠ 0 :=
            fun h0 => hn1c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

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

/-- 1.2.2.4 #27: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi1224r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule29.conditions
      rule29.body rule29.result
      rule29.integrals := by
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2, hi1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule29_fractional_real : rule29.HoldsF .real :=
  rubi1224r27_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule29_fractional_complex : rule29.HoldsF .complex :=
  rubi1224r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.2.4 #35: rewriting as the same integral. -/
theorem rubi1224r35_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions
      rule41.body rule41.result
      rule41.integrals := by
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule41_fractional_real : rule41.HoldsF .real :=
  rubi1224r35_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule41_fractional_complex : rule41.HoldsF .complex :=
  rubi1224r35_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #36: rewriting as the same integral. -/
theorem rubi1224r36_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions
      rule42.body rule42.result
      rule42.integrals := by
  intro env hcs t hF
  simp [rule42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule42_fractional_real : rule42.HoldsF .real :=
  rubi1224r36_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule42_fractional_complex : rule42.HoldsF .complex :=
  rubi1224r36_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #37: rewriting as another integral. -/
theorem rubi1224r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions
      rule43.body rule43.result
      rule43.integrals := by
  intro env hcs t hF
  simp [rule43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rule43_fractional_real : rule43.HoldsF .real :=
  rubi1224r37_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule43_fractional_complex : rule43.HoldsF .complex :=
  rubi1224r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #38: rewriting as another integral. -/
theorem rubi1224r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions
      rule44.body rule44.result
      rule44.integrals := by
  intro env hcs t hF
  simp [rule44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp

theorem rule44_fractional_real : rule44.HoldsF .real :=
  rubi1224r38_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule44_fractional_complex : rule44.HoldsF .complex :=
  rubi1224r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r30` with the condition `a ≠ 0`. -/
def rule32_nondegenerate : CRule :=
  { rule32 with
    id := rule32.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #30: raising `p` by 1. -/
theorem rubi1224r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions
      rule32_nondegenerate.body
        rule32_nondegenerate.result
      rule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule32_nondegenerate, rule32, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hi1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real
  :=
  rubi1224r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF
  .complex :=
  rubi1224r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1224r28` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rule30_nondegenerate : CRule :=
  { rule30 with
    id := rule30.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #28: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi1224r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
        rule30_nondegenerate.result
      rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, rule30, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hl2, hi1, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize P.pow (f * t) (m + (-2)) = W3 at *
  generalize P.pow (a + c * t ^ 4) p = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real
  :=
  rubi1224r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF
  .complex :=
  rubi1224r28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1224r26` with the condition `c ≠ 0`. -/
def rule28_nondegenerate : CRule :=
  { rule28 with
    id := rule28.id ++ "_nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.var "m")) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #26: lowering `p` by 1. -/
theorem rubi1224r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
      rule28_nondegenerate.body
        rule28_nondegenerate.result
      rule28_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule28_nondegenerate, rule28, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hn1, hn2, hi1, -, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : 4 * p + m + 1 = w1 at *
  generalize hw2 : m + 4 * p + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real
  :=
  rubi1224r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF
  .complex :=
  rubi1224r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r29` with the condition `a ≠ 0`. -/
def rule31_nondegenerate : CRule :=
  { rule31 with
    id := rule31.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #29: raising `p` by 1. -/
theorem rubi1224r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule31_nondegenerate.conditions
      rule31_nondegenerate.body
        rule31_nondegenerate.result
      rule31_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule31_nondegenerate, rule31, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd1.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule31_nondegenerate_fractional_real : rule31_nondegenerate.HoldsF .real
  :=
  rubi1224r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule31_nondegenerate_fractional_complex : rule31_nondegenerate.HoldsF
  .complex :=
  rubi1224r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c45` with the condition `c ≠ 0`. -/
def rule45_nondegenerate : CRule :=
  { rule45 with
    id := rule45.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #45: splitting into two integrals. -/
theorem r1224c45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule45_nondegenerate.conditions
      rule45_nondegenerate.body
        rule45_nondegenerate.result
      rule45_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule45_nondegenerate, rule45, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule45_nondegenerate_fractional_real : rule45_nondegenerate.HoldsF .real :=
  r1224c45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule45_nondegenerate_fractional_complex : rule45_nondegenerate.HoldsF .complex
  :=
  r1224c45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1224c46` with the condition `c ≠ 0`. -/
def rule46_nondegenerate : CRule :=
  { rule46 with
    id := rule46.id ++ "_nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #46: splitting into two integrals. -/
theorem r1224c46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule46_nondegenerate.conditions
      rule46_nondegenerate.body
        rule46_nondegenerate.result
      rule46_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule46_nondegenerate, rule46, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (f * t) (m + (-4)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule46_nondegenerate_fractional_real : rule46_nondegenerate.HoldsF .real :=
  r1224c46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule46_nondegenerate_fractional_complex : rule46_nondegenerate.HoldsF .complex
  :=
  r1224c46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1224c47` with the condition `c ≠ 0`. -/
def rule47_nondegenerate : CRule :=
  { rule47 with
    id := rule47.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.var "m") (.int 1),
    .ge (.int 3) (.var "m")] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #47: splitting into two integrals. -/
theorem r1224c47Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions
      rule47_nondegenerate.body
        rule47_nondegenerate.result
      rule47_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule47_nondegenerate, rule47, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, hl1, -, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule47_nondegenerate_fractional_real : rule47_nondegenerate.HoldsF .real :=
  r1224c47Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule47_nondegenerate_fractional_complex : rule47_nondegenerate.HoldsF .complex
  :=
  r1224c47Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c48` with the condition `c ≠ 0`. -/
def rule48_nondegenerate : CRule :=
  { rule48 with
    id := rule48.id ++ "_nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.var "m") (.int 1),
    .ge (.int 3) (.var "m")] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #48: splitting into two integrals. -/
theorem r1224c48Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions
      rule48_nondegenerate.body
        rule48_nondegenerate.result
      rule48_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule48_nondegenerate, rule48, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, hl1, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule48_nondegenerate_fractional_real : rule48_nondegenerate.HoldsF .real :=
  r1224c48Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule48_nondegenerate_fractional_complex : rule48_nondegenerate.HoldsF .complex
  :=
  r1224c48Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c49` with the condition `a ≠ 0`. -/
def rule49_nondegenerate : CRule :=
  { rule49 with
    id := rule49.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #49: splitting into two integrals. -/
theorem r1224c49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule49_nondegenerate.conditions
      rule49_nondegenerate.body
        rule49_nondegenerate.result
      rule49_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule49_nondegenerate, rule49, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule49_nondegenerate_fractional_real : rule49_nondegenerate.HoldsF .real :=
  r1224c49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule49_nondegenerate_fractional_complex : rule49_nondegenerate.HoldsF .complex
  :=
  r1224c49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1224c50` with the condition `a ≠ 0`. -/
def rule50_nondegenerate : CRule :=
  { rule50 with
    id := rule50.id ++ "_nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #50: splitting into two integrals. -/
theorem r1224c50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule50_nondegenerate.conditions
      rule50_nondegenerate.body
        rule50_nondegenerate.result
      rule50_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule50_nondegenerate, rule50, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule50_nondegenerate_fractional_real : rule50_nondegenerate.HoldsF .real :=
  r1224c50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule50_nondegenerate_fractional_complex : rule50_nondegenerate.HoldsF .complex
  :=
  r1224c50Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1224c51` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rule51_nondegenerate : CRule :=
  { rule51 with
    id := rule51.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 3)] ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #51: splitting into two integrals. -/
theorem r1224c51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule51_nondegenerate.conditions
      rule51_nondegenerate.body
        rule51_nondegenerate.result
      rule51_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule51_nondegenerate, rule51, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, hl1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rule51_nondegenerate_fractional_real : rule51_nondegenerate.HoldsF .real :=
  r1224c51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule51_nondegenerate_fractional_complex : rule51_nondegenerate.HoldsF .complex
  :=
  r1224c51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c52` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rule52_nondegenerate : CRule :=
  { rule52 with
    id := rule52.id ++ "_nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 3)] ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #52: splitting into two integrals. -/
theorem r1224c52Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule52_nondegenerate.conditions
      rule52_nondegenerate.body
        rule52_nondegenerate.result
      rule52_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule52_nondegenerate, rule52, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule52_nondegenerate_fractional_real : rule52_nondegenerate.HoldsF .real :=
  r1224c52Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule52_nondegenerate_fractional_complex : rule52_nondegenerate.HoldsF .complex
  :=
  r1224c52Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 1.2.2.4 #85: factoring the quartic over `ℝ`. -/
theorem rule38_fractional_real : rule38.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule38.conditions
    rule38.body rule38.result
      rule38.integrals
  intro env hcs t hF
  simp [rule38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h0, h1⟩ := hF
  obtain ⟨hE, he, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have e0 : e ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id he
  have c0 : c ≠ 0 := by
    rintro rfl
    have h : a = 0 := by
      have : a * e ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 e0)
    exact hQ.self_of_nhds (by rw [h]; ring)
  have hr : 0 ≤ 2 * c ^ 2 * d * e⁻¹ := by
    have h := mul_nonneg (mul_nonneg two_pos.le (sq_nonneg c)) hl.le
    linarith
  have q2 := Real.sq_sqrt hr
  generalize √(2 * c ^ 2 * d * e⁻¹) = q at *
  have hf : ∀ x : ℝ, c * (a + c * x ^ 4) = (c * d * e⁻¹ + -(q * x) + c * x ^ 2) *
    (c * d * e⁻¹ + q * x + c * x ^ 2) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (x ^ 2) * q2
  have hAB : ∀ᶠ x in 𝓝 t, c * d * e⁻¹ + -(q * x) + c * x ^ 2 ≠ 0 ∧ c * d * e⁻¹ + q * x + c * x ^ 2
    ≠ 0 := by
    filter_upwards [hQ] with x h
    exact mul_ne_zero_iff.1 (by rw [← hf]; exact mul_ne_zero c0 h)
  refine ⟨⟨⟨h0, ⟨Or.inl e0, hr⟩, hAB.mono fun x h => Or.inl h.1⟩, h0, ⟨Or.inl e0, hr⟩,
    hAB.mono fun x h => Or.inl h.2⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hAB.self_of_nhds
  have hi : (a + c * t ^ 4)⁻¹ = c * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) *
    (c * d * e⁻¹ + q * t + c * t ^ 2))⁻¹ := by
    rw [← hf]
    have := hQ.self_of_nhds
    field_simp
  rw [hi]
  have hk : d + e * t ^ 2 = e * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) +
    (c * d * e⁻¹ + q * t + c * t ^ 2)) / (2 * c) := by
    field_simp
    ring
  rw [hk]
  generalize c * d * e⁻¹ + -(q * t) + c * t ^ 2 = A at *
  generalize c * d * e⁻¹ + q * t + c * t ^ 2 = B at *
  generalize PowerExt.real.pow (f * t) m = W at *
  field_simp
  ring

theorem rule37_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule37, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * e⁻¹ * (2 * c * d + -1 * b * e)) 2 := by tauto
  have hc0 : c ≠ 0 := by tauto
  have he0 : e ≠ 0 := by tauto
  have hE : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hT : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by tauto
  have hx : P.powDefined (f * x) m := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (c * e⁻¹ * (2 * c * d + -1 * b * e)) 2 = q at *
  obtain ⟨y, rfl⟩ : ∃ y, d = y * e := ⟨d * e⁻¹, by field_simp⟩
  have hs2 : q ^ 2 = c * (2 * c * y - b) := by rw [hs1]; field_simp; ring
  have hE2 : a = c * y ^ 2 := by
    have h2 : e ^ 2 * (a - c * y ^ 2) = 0 := by linear_combination -hE
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 he0))
  have hy : y * e * e⁻¹ = y := by field_simp
  have hy1 : c * (y * e) * e⁻¹ = c * y := by field_simp
  simp only [hy, hy1] at hF ⊢
  have hf : c * (a + b * x ^ 2 + c * x ^ 4) = (c * y + -1 * q * x + c * x ^ 2) * (c * y + q * x + c * x ^ 2) := by
    rw [hE2]
    linear_combination x ^ 2 * hs2
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero hc0 hT)
  have hv' : a + b * x ^ 2 + c * x ^ 4 = c⁻¹ * ((c * y + -1 * q * x + c * x ^ 2) * (c * y + q * x + c * x ^ 2)) := by rw [← hf]; field_simp
  have h2c := mul_ne_zero two_ne_zero hc0
  refine ⟨by tauto, ?_⟩
  rw [hv']
  clear hc hv hF hf hv' hs1 hs2 h1 hT hE hE2 hy hy1 h2c
  generalize e1 : c * y + -1 * q * x + c * x ^ 2 = D1 at *
  generalize e2 : c * y + q * x + c * x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ =>
    rule37_linear (Laws.realWith E)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ =>
    rule37_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #31: lowering the exponent of `f x` by two. -/
theorem rubi1224r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body
      rule33_nondegenerate.result rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, -, hc, hn⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic a b c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  rubi1224r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex :=
  rubi1224r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #32: lowering the exponent of `f x` by two, `b = 0`. -/
theorem rubi1224r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions
      rule34_nondegenerate.body
      rule34_nondegenerate.result rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hc, hn⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_biquadratic a c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  rubi1224r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  rubi1224r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #33: raising the exponent of `f x` by two. -/
theorem rubi1224r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule35_nondegenerate.conditions
      rule35_nondegenerate.body
      rule35_nondegenerate.result rule35_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule35_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic a b c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule35_nondegenerate_fractional_real : rule35_nondegenerate.HoldsF .real :=
  rubi1224r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule35_nondegenerate_fractional_complex : rule35_nondegenerate.HoldsF .complex :=
  rubi1224r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #34: raising the exponent of `f x` by two, `b = 0`. -/
theorem rubi1224r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body
      rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule36_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_biquadratic a c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  rubi1224r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex :=
  rubi1224r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_2_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_4.rule45_fractional_complex : OSR.Rubi.S1_2_2_4.rule45.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule45_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule45, OSR.Rubi.S1_2_2_4.rule45_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule45_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule45_fractional_real : OSR.Rubi.S1_2_2_4.rule45.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule45_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule45, OSR.Rubi.S1_2_2_4.rule45_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule45_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule46_fractional_complex : OSR.Rubi.S1_2_2_4.rule46.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule46_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule46, OSR.Rubi.S1_2_2_4.rule46_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule46_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule46_fractional_real : OSR.Rubi.S1_2_2_4.rule46.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule46_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule46, OSR.Rubi.S1_2_2_4.rule46_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule46_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule47_fractional_complex : OSR.Rubi.S1_2_2_4.rule47.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule47_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule47, OSR.Rubi.S1_2_2_4.rule47_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule47_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule47_fractional_real : OSR.Rubi.S1_2_2_4.rule47.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule47_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule47, OSR.Rubi.S1_2_2_4.rule47_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule47_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule48_fractional_complex : OSR.Rubi.S1_2_2_4.rule48.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule48_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule48, OSR.Rubi.S1_2_2_4.rule48_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule48_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule48_fractional_real : OSR.Rubi.S1_2_2_4.rule48.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule48_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule48, OSR.Rubi.S1_2_2_4.rule48_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule48_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule49_fractional_complex : OSR.Rubi.S1_2_2_4.rule49.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule49, OSR.Rubi.S1_2_2_4.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule49_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule49_fractional_real : OSR.Rubi.S1_2_2_4.rule49.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule49, OSR.Rubi.S1_2_2_4.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule49_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule50_fractional_complex : OSR.Rubi.S1_2_2_4.rule50.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule50, OSR.Rubi.S1_2_2_4.rule50_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule50_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule50_fractional_real : OSR.Rubi.S1_2_2_4.rule50.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule50, OSR.Rubi.S1_2_2_4.rule50_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule50_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule28_fractional_complex : OSR.Rubi.S1_2_2_4.rule28.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule28_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule28, OSR.Rubi.S1_2_2_4.rule28_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule28_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule28_fractional_real : OSR.Rubi.S1_2_2_4.rule28.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule28_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule28, OSR.Rubi.S1_2_2_4.rule28_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule28_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule30_fractional_complex : OSR.Rubi.S1_2_2_4.rule30.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule30, OSR.Rubi.S1_2_2_4.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule30_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule30_fractional_real : OSR.Rubi.S1_2_2_4.rule30.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule30, OSR.Rubi.S1_2_2_4.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule30_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule31_fractional_complex : OSR.Rubi.S1_2_2_4.rule31.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule31, OSR.Rubi.S1_2_2_4.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule31_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule31_fractional_real : OSR.Rubi.S1_2_2_4.rule31.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule31, OSR.Rubi.S1_2_2_4.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule31_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule32_fractional_complex : OSR.Rubi.S1_2_2_4.rule32.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule32, OSR.Rubi.S1_2_2_4.rule32_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule32_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule32_fractional_real : OSR.Rubi.S1_2_2_4.rule32.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule32, OSR.Rubi.S1_2_2_4.rule32_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule32_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule33_listRule31_complex : OSR.Rubi.S1_2_2_4.rule33_listRule31.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.rule33_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31, OSR.Rubi.S1_2_2_4.rule33_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.rule33_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule33_listRule31_fractional_complex : OSR.Rubi.S1_2_2_4.rule33_listRule31.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule33_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31, OSR.Rubi.S1_2_2_4.rule33_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.rule33_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule33_listRule31_fractional_real : OSR.Rubi.S1_2_2_4.rule33_listRule31.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule33_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31, OSR.Rubi.S1_2_2_4.rule33_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule33_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule33_listRule31_real : OSR.Rubi.S1_2_2_4.rule33_listRule31.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule33_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31, OSR.Rubi.S1_2_2_4.rule33_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule33_listRule31])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule33_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule34_listRule32_complex : OSR.Rubi.S1_2_2_4.rule34_listRule32.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32, OSR.Rubi.S1_2_2_4.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h3 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.rule34_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule34_listRule32_fractional_complex : OSR.Rubi.S1_2_2_4.rule34_listRule32.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32, OSR.Rubi.S1_2_2_4.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h3 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.rule34_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule34_listRule32_fractional_real : OSR.Rubi.S1_2_2_4.rule34_listRule32.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32, OSR.Rubi.S1_2_2_4.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h3 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule34_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule34_listRule32_real : OSR.Rubi.S1_2_2_4.rule34_listRule32.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32, OSR.Rubi.S1_2_2_4.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h3 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule34_listRule32])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule34_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule35_complex : OSR.Rubi.S1_2_2_4.rule35.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.rule35_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule35, OSR.Rubi.S1_2_2_4.rule35_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.rule35_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule35_fractional_complex : OSR.Rubi.S1_2_2_4.rule35.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule35_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule35, OSR.Rubi.S1_2_2_4.rule35_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.rule35_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule35_fractional_real : OSR.Rubi.S1_2_2_4.rule35.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule35_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule35, OSR.Rubi.S1_2_2_4.rule35_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule35_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule35_real : OSR.Rubi.S1_2_2_4.rule35.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule35_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule35, OSR.Rubi.S1_2_2_4.rule35_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule35])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule35_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule36_complex : OSR.Rubi.S1_2_2_4.rule36.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.rule36_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule36, OSR.Rubi.S1_2_2_4.rule36_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h1 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.rule36_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule36_fractional_complex : OSR.Rubi.S1_2_2_4.rule36.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule36_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule36, OSR.Rubi.S1_2_2_4.rule36_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h1 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.rule36_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule36_fractional_real : OSR.Rubi.S1_2_2_4.rule36.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule36_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule36, OSR.Rubi.S1_2_2_4.rule36_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h1 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule36_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule36_real : OSR.Rubi.S1_2_2_4.rule36.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule36_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule36, OSR.Rubi.S1_2_2_4.rule36_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h1 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule36])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule36_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.2.2.4 #86, with b^2 - 4 a c ≥ 0. -/
def rule39_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r86_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:86"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202447
  description := "RUBI 1.2.2.4 #86"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:86" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#86"

theorem rule39_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions rule39_nondegenerate.body rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, Hg1⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (H10)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hn6 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg1) H1))
  refine ⟨⟨⟨H9, (L.root_of_nonneg _ Hg1), hn3⟩, H9, (L.root_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), hn6⟩, (L.root_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real := rule39_nondegenerate_linear Laws.real

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex := rule39_nondegenerate_linear Laws.complex

/-- RUBI 1.2.2.4 #87, with -a c ≥ 0. -/
def rule40_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r87_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "a", "c"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202448
  description := "RUBI 1.2.2.4 #87"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:87" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#87"

theorem rule40_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40_nondegenerate.conditions rule40_nondegenerate.body rule40_nondegenerate.result rule40_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H6) (H8)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))))
  refine ⟨⟨⟨H7, (L.root_of_nonneg _ Hg1), hn3⟩, H7, (L.root_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), hn6⟩, (L.root_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)))
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (-1 * a * c) 2 = X2 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X2 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X2 + c * x ^ 2 = D2 at *
  generalize eD3 : X2 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule40_nondegenerate_fractional_real : rule40_nondegenerate.HoldsF .real := rule40_nondegenerate_linear Laws.real

theorem rule40_nondegenerate_fractional_complex : rule40_nondegenerate.HoldsF .complex := rule40_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S1_2_2_4
