module

public import OSR.Toolkit.OffLogLaws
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
public import OSR.Rubi.C7.S7.Lemmas
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rule120_real : rule120.Holds .real := Toolkit.basic _ _ _

theorem rule120_complex : rule120.Holds .complex := Toolkit.basic _ _ _

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false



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

/-- integration.rubi_7_3_1_r118 with non-degeneracy conditions (numerically checked) -/
def rule106_listRule118Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r118_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:118"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15417
  description := "RUBI 7.3.1 #118"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:118" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#118"

/-- integration.rubi_7_3_1_r123 with non-degeneracy conditions (numerically checked) -/
def rule111_listRule123Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r123_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:123"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10001
  description := "RUBI 7.3.1 #123"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:123" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#123"

/-- integration.rubi_7_3_1_r124 with non-degeneracy conditions (numerically checked) -/
def rule112_listRule124Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r124_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:124"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15227
  description := "RUBI 7.3.1 #124"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:124" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#124"

/-- integration.rubi_7_3_4_r103 with non-degeneracy conditions (numerically checked) -/
def rule111_listRule103_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r103_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:103"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 10108
  description := "RUBI 7.3.4 #103"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:103" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#103"

/-- integration.rubi_7_3_4_r104 with non-degeneracy conditions (numerically checked) -/
def rule112_listRule104_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r104_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15426
  description := "RUBI 7.3.4 #104"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:104" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#104"

/-- integration.rubi_7_3_4_r98 with non-degeneracy conditions (numerically checked) -/
def rule106_listRule98_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r98_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:98"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15413
  description := "RUBI 7.3.4 #98"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:98" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#98"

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

theorem rule119_listRule107_real : rule119_listRule107.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule119_listRule107.conditions rule119_listRule107.body rule119_listRule107.result rule119_listRule107.integrals
  intro env hc t hF
  rcases hk_m : intValue? (env "m") with _ | k_m
  · exfalso; have h := hF.self_of_nhds; simp [rule119_listRule107, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m] at h
  rcases hk_q : intValue? (env "q") with _ | k_q
  · exfalso; have h := hF.self_of_nhds; simp [rule119_listRule107, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule119_listRule107, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rule119_listRule107, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rule119_listRule107, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
  · simp only [rule119_listRule107, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rule119_listRule107, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hb
    have hfun : (fun w => eval Interp.real (recEnv env (rule119_listRule107.integrals.map (·.1)) Φ "x" w) rule119_listRule107.result) =
        fun w => eval Interp.real env (.var "a") * Φ "I1" w + eval Interp.real env (.var "b") * Φ "I2" w := by
      funext w; simp [rule119_listRule107, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule119_listRule107, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    first | ring1 | ring_nf | (trace_state; sorry)

theorem rule119_listRule127Section7_3_1_real : rule119_listRule127Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule119_listRule127Section7_3_1.conditions rule119_listRule127Section7_3_1.body rule119_listRule127Section7_3_1.result rule119_listRule127Section7_3_1.integrals
  intro env hc t hF
  rcases hk_m : intValue? (env "m") with _ | k_m
  · exfalso; have h := hF.self_of_nhds; simp [rule119_listRule127Section7_3_1, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m] at h
  rcases hk_q : intValue? (env "q") with _ | k_q
  · exfalso; have h := hF.self_of_nhds; simp [rule119_listRule127Section7_3_1, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule119_listRule127Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rule119_listRule127Section7_3_1, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rule119_listRule127Section7_3_1, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
  · simp only [rule119_listRule127Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rule119_listRule127Section7_3_1, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hb
    have hfun : (fun w => eval Interp.real (recEnv env (rule119_listRule127Section7_3_1.integrals.map (·.1)) Φ "x" w) rule119_listRule127Section7_3_1.result) =
        fun w => eval Interp.real env (.var "a") * Φ "I1" w + eval Interp.real env (.var "b") * Φ "I2" w := by
      funext w; simp [rule119_listRule127Section7_3_1, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule119_listRule127Section7_3_1, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    first | ring1 | ring_nf | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule103_listRule95_real : rule103_listRule95.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule103_listRule95.conditions rule103_listRule95.body rule103_listRule95.result rule103_listRule95.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule103_listRule95, Defined, eval, Interp.real, hk_m, i2, im1] at h
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rule103_listRule95, Defined, eval, Interp.real, hk_m, hk_q, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule103_listRule95, Defined, eval, Interp.real, hk_m, hk_q, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hk_q
  have hkm : km < 0 := by
    have h := hc (.gt (.int 0) (.var "m")) (by simp [rule103_listRule95])
    simp [Cond.Holds, Defined, eval, Interp.real, h_m] at h; exact_mod_cast h
  have hkq : kq < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rule103_listRule95])
    simp [Cond.Holds, Defined, eval, Interp.real, h_q] at h; exact_mod_cast h
  have heq : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rule103_listRule95])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h; linear_combination h
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule103_listRule95.body →
      w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 ∧ (kp < 0 → env "a" + env "b" * Real.artanh (env "c" * w) ≠ 0) ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rule103_listRule95, Defined, eval, Interp.real, hk_m, hk_q, hk_p, i2, im1, hkm, show kq < 0 by omega] at h
    first | tauto | (trace_state; sorry)
  obtain ⟨ht0, hB, -, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hB; rw [heq, h0]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule103_listRule95, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, Interp.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1, show kq + 1 < 0 by omega] at hw ⊢
      first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule103_listRule95, Defined, eval, recEnv, Interp.real, i2, im1, hd0]
  · simp only [rule103_listRule95, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule103_listRule95.integrals.map (·.1)) Φ "x" w) rule103_listRule95.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d")⁻¹ * Φ "I2" w := by
      funext w; simp [rule103_listRule95, eval, recEnv, Interp.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule103_listRule95, eval, Interp.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1]
    rw [zpow_add_one₀ hB kq, zpow_add₀ ht0 km 2]
    generalize t ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    generalize (env "d" + env "e" * t ^ 2) ^ kq = Q
    field_simp
    ring

theorem rule103_listRule115Section7_3_1_real : rule103_listRule115Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule103_listRule115Section7_3_1.conditions rule103_listRule115Section7_3_1.body rule103_listRule115Section7_3_1.result rule103_listRule115Section7_3_1.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule103_listRule115Section7_3_1, Defined, eval, Interp.real, hk_m, i2, im1] at h
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rule103_listRule115Section7_3_1, Defined, eval, Interp.real, hk_m, hk_q, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule103_listRule115Section7_3_1, Defined, eval, Interp.real, hk_m, hk_q, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hk_q
  have hkm : km < 0 := by
    have h := hc (.gt (.int 0) (.var "m")) (by simp [rule103_listRule115Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, h_m] at h; exact_mod_cast h
  have hkq : kq < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rule103_listRule115Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, h_q] at h; exact_mod_cast h
  have heq : env "e" = -(env "c" ^ 2 * env "d") := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rule103_listRule115Section7_3_1])
    simp [Cond.Holds, Defined, eval, Interp.real, i2] at h; linear_combination h
  have em2 : intValue? (env "m" + 2) = some (km + 2) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule103_listRule115Section7_3_1.body →
      w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 ∧ (kp < 0 → env "a" + env "b" * Real.artanh (env "c" * w) ≠ 0) ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rule103_listRule115Section7_3_1, Defined, eval, Interp.real, hk_m, hk_q, hk_p, i2, im1, hkm, show kq < 0 by omega] at h
    first | tauto | (trace_state; sorry)
  obtain ⟨ht0, hB, -, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hB; rw [heq, h0]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule103_listRule115Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, Interp.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1, show kq + 1 < 0 by omega] at hw ⊢
      first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule103_listRule115Section7_3_1, Defined, eval, recEnv, Interp.real, i2, im1, hd0]
  · simp only [rule103_listRule115Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule103_listRule115Section7_3_1.integrals.map (·.1)) Φ "x" w) rule103_listRule115Section7_3_1.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d")⁻¹ * Φ "I2" w := by
      funext w; simp [rule103_listRule115Section7_3_1, eval, recEnv, Interp.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule103_listRule115Section7_3_1, eval, Interp.real, hk_m, hk_q, hk_p, em2, eq1, i2, im1]
    rw [zpow_add_one₀ hB kq, zpow_add₀ ht0 km 2]
    generalize t ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    generalize (env "d" + env "e" * t ^ 2) ^ kq = Q
    field_simp
    ring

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

theorem rule111_listRule123Section7_3_1_nondegenerate_real : rule111_listRule123Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule111_listRule123Section7_3_1_nondegenerate.conditions rule111_listRule123Section7_3_1_nondegenerate.body
    rule111_listRule123Section7_3_1_nondegenerate.result rule111_listRule123Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1)))
      (.int 0)) (by simp [rule111_listRule123Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨-, he⟩, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule111_listRule123Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule111_listRule123Section7_3_1_nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule111_listRule123Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, Toolkit.intValue_real_two] at h
    tauto
  have hden : ∀ w, -1 < env "c" * w → env "c" * w < 1 → 1 - env "c" ^ 2 * w ^ 2 ≠ 0 := by
    intro w h1 h2
    have := Toolkit.one_sub_sq_ne_zero_of_mem h1 h2
    rwa [mul_pow] at this
  obtain ⟨hk0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule111_listRule123Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hD := hden w hb.2.1 hb.2.2
    simp [Defined, eval, Interp.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    refine ⟨fun h => hb.1 (by omega), fun h0 => hD (by linear_combination h0)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule111_listRule123Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hq1,
      hb.2.1, hb.2.2]
    intro h
    exact hb.1 (by omega)
  · simp only [rule111_listRule123Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "d" + env "e" * t ^ 2) ^ (k + 1) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule111_listRule123Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule111_listRule123Section7_3_1_nondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (k + 1) * (env "a" + env "b" *
          Real.artanh (env "c" * w)) * (2 * env "e" * (env "q" + 1))⁻¹ +
          -(env "b" * env "c") * (2 * env "e" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rule111_listRule123Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule111_listRule123Section7_3_1_nondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rule111_listRule123Section7_3_1_nondegenerate, eval, Interp.real, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine (((hP.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1, mul_pow]
    have hD := hden t hc1 hc2
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize Real.artanh (env "c" * t) = T
    field_simp
    ring

theorem rule111_listRule103_nondegenerate_real : rule111_listRule103_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule111_listRule103_nondegenerate.conditions rule111_listRule103_nondegenerate.body
    rule111_listRule103_nondegenerate.result rule111_listRule103_nondegenerate.integrals
  exact rule111_listRule123Section7_3_1_nondegenerate_real

theorem rule112_listRule124Section7_3_1_nondegenerate_real : rule112_listRule124Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule112_listRule124Section7_3_1_nondegenerate.conditions rule112_listRule124Section7_3_1_nondegenerate.body
    rule112_listRule124Section7_3_1_nondegenerate.result rule112_listRule124Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1)))
      (.int 0)) (by simp [rule112_listRule124Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨-, he⟩, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule112_listRule124Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule112_listRule124Section7_3_1_nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule112_listRule124Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] at h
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
  · simp only [rule112_listRule124Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hD := hden w hb.2.1.2 hb.2.1.1 hb.2.2.1 hb.2.2.2
    simp [Defined, eval, Interp.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    refine ⟨fun h => hb.1 (by omega), fun h0 => hD (by linear_combination h0)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule112_listRule124Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hq1,
      hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
    intro h
    exact hb.1 (by omega)
  · simp only [rule112_listRule124Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "d" + env "e" * t ^ 2) ^ (k + 1) * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e1, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule112_listRule124Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule112_listRule124Section7_3_1_nondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (k + 1) * (env "a" + env "b" *
          Real.artanh (env "c" * w)⁻¹) * (2 * env "e" * (env "q" + 1))⁻¹ +
          -(env "b" * env "c") * (2 * env "e" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rule112_listRule124Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule112_listRule124Section7_3_1_nondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      simp [rule112_listRule124Section7_3_1_nondegenerate, eval, Interp.real, hkq, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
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
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize Real.artanh (env "c" * t)⁻¹ = T
    field_simp
    ring

theorem rule112_listRule104_nondegenerate_real : rule112_listRule104_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule112_listRule104_nondegenerate.conditions rule112_listRule104_nondegenerate.body
    rule112_listRule104_nondegenerate.result rule112_listRule104_nondegenerate.integrals
  exact rule112_listRule124Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule106_listRule118Section7_3_1_nondegenerate_real : rule106_listRule118Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule106_listRule118Section7_3_1_nondegenerate.conditions rule106_listRule118Section7_3_1_nondegenerate.body
    rule106_listRule118Section7_3_1_nondegenerate.result rule106_listRule118Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule106_listRule118Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule106_listRule118Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hqneg : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rule106_listRule118Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpneg : env "p" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rule106_listRule118Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule106_listRule118Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule106_listRule118Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule106_listRule118Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hp : env "p" = (l : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : k < -1 := by rw [hq] at hqneg; exact_mod_cast hqneg
  have hl : l < -1 := by rw [hp] at hpneg; exact_mod_cast hpneg
  have hk0 : k < 0 := by omega
  have hl0 : l < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have epp : intValue? (env "p" + 1) = some (l + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule106_listRule118Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧
        env "a" + env "b" * Real.artanh (w⁻¹ * (env "c")⁻¹) ≠ 0 ∧
        (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule106_listRule118Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0, hl0]
      at h
    tauto
  obtain ⟨hD0, hA0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  have hA0' : env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ ≠ 0 := by rw [mul_inv_rev]; exact hA0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule106_listRule118Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, Interp.real, em1, hkq, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2.1.1,
        hB.2.2.1.2, hB.2.2.2.1, hB.2.2.2.2]
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, Interp.real, ep1, hkq, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2.1.1,
        hB.2.2.1.2, hB.2.2.2.1, hB.2.2.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule106_listRule118Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, eq1, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb,
      hcz, hd, hp1, hB.1, hB.2.1, hB.2.2.1.2, hB.2.2.2.1, hB.2.2.2.2]
  · simp only [rule106_listRule118Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ (j - 1) * (env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, em1, hkq, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (j + 1) * (env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 1)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, ep1, hkq, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule106_listRule118Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule106_listRule118Section7_3_1_nondegenerate.result) =
        fun w => w ^ j * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (l + 1) *
            (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹ +
          -env "m" * (env "b" * env "c" * (env "p" + 1))⁻¹ * Φ "I1" w +
          env "c" * (env "m" + 2 * env "q" + 2) * (env "b" * (env "p" + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rule106_listRule118Section7_3_1_nondegenerate, eval, recEnv, Interp.real, hkm, eq1, epp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule106_listRule118Section7_3_1_nondegenerate.body =
        t ^ j * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l := by
      simp [rule106_listRule118Section7_3_1_nondegenerate, eval, Interp.real, hkm, hkq, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hX := hasDerivAt_zpow j t (Or.inl ht0)
    have hQ := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hP := (hasDerivAt_zpow (l + 1) _ (Or.inl hA0')).comp t hA
    refine ((((hX.mul hQ).mul hP).mul_const _).add (hΦ1'.const_mul _) |>.add
      (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, add_sub_cancel_right]
    have x1 : t ^ j = t ^ (j - 1) * t := by
      rw [← zpow_add_one₀ ht0, sub_add_cancel]
    have x2 : t ^ (j + 1) = t ^ (j - 1) * t ^ 2 := by
      rw [show j + 1 = (j - 1) + 2 by ring, zpow_add₀ ht0]; norm_cast
    rw [x2, x1, zpow_add_one₀ hD0, zpow_add_one₀ hA0']
    have hjr : ((j : ℤ) : ℝ) = env "m" := hm.symm
    have hk1r : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    have hl1r : ((l + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hjr, hk1r, hl1r]
    have hD := S7_3.one_sub_sq_inv_ne hct h1 h2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize t ^ (j - 1) = P
    generalize (env "d" + env "e" * t ^ 2) ^ k = Q
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    rw [hdenD, he']
    field_simp
    ring

theorem rule106_listRule98_nondegenerate_real : rule106_listRule98_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule106_listRule98_nondegenerate.conditions rule106_listRule98_nondegenerate.body
    rule106_listRule98_nondegenerate.result rule106_listRule98_nondegenerate.integrals
  exact rule106_listRule118Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.1 #127: splitting into two integrals. -/
theorem rubi731r127_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule119_listRule127Section7_3_1.conditions
      rule119_listRule127Section7_3_1.body rule119_listRule127Section7_3_1.result
      rule119_listRule127Section7_3_1.integrals := by
  intro env _ t hF
  simp [rule119_listRule127Section7_3_1, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbci h1 h2
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  field_simp

theorem rule119_listRule127Section7_3_1_fractional_real : rule119_listRule127Section7_3_1.HoldsF .real :=
  rubi731r127_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule119_listRule127Section7_3_1_fractional_complex : rule119_listRule127Section7_3_1.HoldsF .complex :=
  rubi731r127_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #115: splitting into two integrals. -/
theorem rubi731r115_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule103_listRule115Section7_3_1.conditions
      rule103_listRule115Section7_3_1.body rule103_listRule115Section7_3_1.result
      rule103_listRule115Section7_3_1.integrals := by
  intro env hcs t hF
  simp [rule103_listRule115Section7_3_1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, hi2, hl1, hi3, ho1, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W3 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rule103_listRule115Section7_3_1_fractional_real : rule103_listRule115Section7_3_1.HoldsF .real :=
  rubi731r115_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule103_listRule115Section7_3_1_fractional_complex : rule103_listRule115Section7_3_1.HoldsF .complex :=
  rubi731r115_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #123: raising `q` by 1. -/
theorem rubi731r123Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule111_listRule123Section7_3_1_nondegenerate.conditions
      rule111_listRule123Section7_3_1_nondegenerate.body rule111_listRule123Section7_3_1_nondegenerate.result
      rule111_listRule123Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule111_listRule123Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule111_listRule123Section7_3_1_nondegenerate_fractional_real : rule111_listRule123Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r123Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule111_listRule123Section7_3_1_nondegenerate_fractional_complex : rule111_listRule123Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r123Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #124: raising `q` by 1. -/
theorem rubi731r124Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule112_listRule124Section7_3_1_nondegenerate.conditions
      rule112_listRule124Section7_3_1_nondegenerate.body rule112_listRule124Section7_3_1_nondegenerate.result
      rule112_listRule124Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule112_listRule124Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_of_closed_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule112_listRule124Section7_3_1_nondegenerate_fractional_real : rule112_listRule124Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r124Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule112_listRule124Section7_3_1_nondegenerate_fractional_complex : rule112_listRule124Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r124Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.3.1 #118: splitting into two integrals. -/
theorem rubi731r118Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule106_listRule118Section7_3_1_nondegenerate.conditions
      rule106_listRule118Section7_3_1_nondegenerate.body rule106_listRule118Section7_3_1_nondegenerate.result
      rule106_listRule118Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule106_listRule118Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, hl1, hl2, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbe.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hd2.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbe0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 2 * q + 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz7
  grind

theorem rule106_listRule118Section7_3_1_nondegenerate_fractional_real : rule106_listRule118Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r118Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule106_listRule118Section7_3_1_nondegenerate_fractional_complex : rule106_listRule118Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r118Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

end OSR.Rubi.S7_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1, OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1, OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_real : OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1, OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1, OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1, OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_real : OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1, OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1, OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1, OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_real : OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1, OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule111_listRule103_fractional_complex : OSR.Rubi.S7_3_4.rule111_listRule103.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule111_listRule103, OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule111_listRule103_fractional_real : OSR.Rubi.S7_3_4.rule111_listRule103.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule111_listRule103, OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule111_listRule103_real : OSR.Rubi.S7_3_4.rule111_listRule103.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule111_listRule103, OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule111_listRule103])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule111_listRule123Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule112_listRule104_fractional_complex : OSR.Rubi.S7_3_4.rule112_listRule104.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule112_listRule104, OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule112_listRule104_fractional_real : OSR.Rubi.S7_3_4.rule112_listRule104.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule112_listRule104, OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule112_listRule104_real : OSR.Rubi.S7_3_4.rule112_listRule104.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule112_listRule104, OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "q") (.int (-1))) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      have h2 := h (.ne (.var "q") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule112_listRule104])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule112_listRule124Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule106_listRule98_fractional_complex : OSR.Rubi.S7_3_4.rule106_listRule98.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule106_listRule98, OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule106_listRule98_fractional_real : OSR.Rubi.S7_3_4.rule106_listRule98.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule106_listRule98, OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule106_listRule98_real : OSR.Rubi.S7_3_4.rule106_listRule98.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule106_listRule98, OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule106_listRule98])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule106_listRule118Section7_3_1_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule121_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule121.conditions rule121.body rule121.result rule121.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule121, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H10⟩, hp1.1⟩, ?_⟩
  ring

theorem rule121_fractional_real : rule121.HoldsF .real := rule121_linear Laws.real

theorem rule121_fractional_complex : rule121.HoldsF .complex := rule121_linear Laws.complex

theorem rule122_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule122.conditions rule122.body rule122.result rule122.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule122, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨⟨H8, H9⟩, hp2.1⟩, H11⟩, hp1.1⟩, ?_⟩
  ring

theorem rule122_fractional_real : rule122.HoldsF .real := rule122_linear Laws.real

theorem rule122_fractional_complex : rule122.HoldsF .complex := rule122_linear Laws.complex

/-- RUBI 7.3.1 #125, with -e d^(-1) ≥ 0. -/
def rule115_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r125_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:125"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 207458
  description := "RUBI 7.3.1 #125"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:125" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#125"

theorem rule115_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule115_nondegenerate.conditions rule115_nondegenerate.body rule115_nondegenerate.result rule115_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule115_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, Hg2⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2]
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg2)]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3)))))) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨H6, hp1.1⟩, ⟨H3, (L.root_of_nonneg _ Hg2)⟩, hn3⟩, ⟨H6, hp1.1⟩, ⟨H3,
      (L.root_of_nonneg _ Hg2)⟩, hn5⟩, ⟨⟨⟨H3, (L.root_of_nonneg _ Hg2)⟩, hn6⟩, ⟨H3,
      (L.root_of_nonneg _ Hg2)⟩, hn6⟩, ?_⟩
  have hx1 : (a + I.fn .arctanh (c * x) * b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : I.root (-1 * e
      * d⁻¹) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3))))
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg2)]; field_simp
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule115_nondegenerate_fractional_real : rule115_nondegenerate.HoldsF .real := rule115_nondegenerate_linear Laws.real

theorem rule115_nondegenerate_fractional_complex : rule115_nondegenerate.HoldsF .complex := rule115_nondegenerate_linear Laws.complex

/-- RUBI 7.3.1 #126, with -e d^(-1) ≥ 0. -/
def rule116_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r126_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:126"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 207459
  description := "RUBI 7.3.1 #126"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:126" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#126"

theorem rule116_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule116_nondegenerate.conditions rule116_nondegenerate.body rule116_nondegenerate.result rule116_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule116_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, Hg2⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2]
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg2)]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3)))))) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, hp1.1⟩, ⟨H3, (L.root_of_nonneg _ Hg2)⟩, hn3⟩, ⟨⟨H6, H7⟩, hp1.1⟩, ⟨H3,
      (L.root_of_nonneg _ Hg2)⟩, hn5⟩, ⟨⟨⟨H3, (L.root_of_nonneg _ Hg2)⟩, hn6⟩, ⟨H3,
      (L.root_of_nonneg _ Hg2)⟩, hn6⟩, ?_⟩
  have hx1 : (a + I.fn .arctanh (c * x)⁻¹ * b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : I.root (-1 * e
      * d⁻¹) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3))))
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg2)]; field_simp
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule116_nondegenerate_fractional_real : rule116_nondegenerate.HoldsF .real := rule116_nondegenerate_linear Laws.real

theorem rule116_nondegenerate_fractional_complex : rule116_nondegenerate.HoldsF .complex := rule116_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule105_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule105.conditions rule105.body rule105.result rule105.integrals :=
        by
  refine L.reduction (derivative% rule105) rfl (by decide) fun env hc x hF => ?_
  simp only [rule105, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FnDeriv.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule105_fractional_real : rule105.HoldsF .real := rule105_reduction Laws.real .real .real

theorem rule105_fractional_complex : rule105.HoldsF .complex :=
    rule105_reduction Laws.complex .complex .complex

theorem rule105_listRule117Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule105_listRule117Section7_3_1.conditions
        rule105_listRule117Section7_3_1.body rule105_listRule117Section7_3_1.result
        rule105_listRule117Section7_3_1.integrals := by
  refine L.reduction (derivative% rule105_listRule117Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule105_listRule117Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FnDeriv.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule105_listRule117Section7_3_1_fractional_real : rule105_listRule117Section7_3_1.HoldsF
    .real := rule105_listRule117Section7_3_1_reduction Laws.real .real .real

theorem rule105_listRule117Section7_3_1_fractional_complex : rule105_listRule117Section7_3_1.HoldsF
    .complex := rule105_listRule117Section7_3_1_reduction Laws.complex .complex .complex

theorem rule105_listRule97_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule105_listRule97.conditions rule105_listRule97.body
        rule105_listRule97.result rule105_listRule97.integrals := by
  refine L.reduction (derivative% rule105_listRule97) rfl (by decide) fun env hc x hF => ?_
  simp only [rule105_listRule97, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FnDeriv.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule105_listRule97_fractional_real : rule105_listRule97.HoldsF .real :=
    rule105_listRule97_reduction Laws.real .real .real

theorem rule105_listRule97_fractional_complex : rule105_listRule97.HoldsF .complex :=
    rule105_listRule97_reduction Laws.complex .complex .complex

theorem rule127_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (lc : LogCalc I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule127.conditions rule127.body rule127.result rule127.integrals :=
        by
  refine L.reduction (derivative% rule127) rfl (by decide) fun env hc x hF => ?_
  simp only [rule127, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (c * x) * b) ^ k1
      * (a + I.fn .arctanh (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (c * x) * b) ^ k1
      * (a + I.fn .arctanh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, hz1])
  have hp3 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * c * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * d * ((k1 : 𝕜) + 1) = b * c * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FnDeriv.arctanh ic H7 rfl, fun _ => FnDeriv.ln lc H9 rfl⟩, ?_⟩
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(c ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule127_v2fractional_real : CRule.HoldsFX rule127.heads rule127 .real :=
  ⟨by simp [Supported, rule127.heads], fun E _ =>
    rule127_reduction (Laws.realWith E) (OrderLaws.realWith E) (LogCalc.realWith E)
      (invCalc_realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule127_v2fractional_complex : CRule.HoldsFX rule127.heads rule127 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule127.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule127_reduction (Laws.offLog E) (OrderLaws.offLog E) (LogCalc.offLog E) (invCalc_offLog E)

theorem rule127_listRule135Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (lc : LogCalc I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule127_listRule135Section7_3_1.conditions
        rule127_listRule135Section7_3_1.body rule127_listRule135Section7_3_1.result
        rule127_listRule135Section7_3_1.integrals := by
  refine L.reduction (derivative% rule127_listRule135Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule127_listRule135Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (c * x) * b) ^ k1
      * (a + I.fn .arctanh (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (c * x) * b) ^ k1
      * (a + I.fn .arctanh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, hz1])
  have hp3 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * c * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * d * ((k1 : 𝕜) + 1) = b * c * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FnDeriv.arctanh ic H7 rfl, fun _ => FnDeriv.ln lc H9 rfl⟩, ?_⟩
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(c ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule127_listRule135Section7_3_1_v2fractional_real :
    CRule.HoldsFX rule127_listRule135Section7_3_1.heads rule127_listRule135Section7_3_1 .real :=
  ⟨by simp [Supported, rule127_listRule135Section7_3_1.heads], fun E _ =>
    rule127_listRule135Section7_3_1_reduction (Laws.realWith E) (OrderLaws.realWith E)
      (LogCalc.realWith E) (invCalc_realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule127_listRule135Section7_3_1_v2fractional_complex :
    CRule.HoldsFX rule127_listRule135Section7_3_1.heads rule127_listRule135Section7_3_1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule127_listRule135Section7_3_1.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule127_listRule135Section7_3_1_reduction (Laws.offLog E) (OrderLaws.offLog E)
        (LogCalc.offLog E) (invCalc_offLog E)

theorem rule127_listRule115_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (lc : LogCalc I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule127_listRule115.conditions rule127_listRule115.body
        rule127_listRule115.result rule127_listRule115.integrals := by
  refine L.reduction (derivative% rule127_listRule115) rfl (by decide) fun env hc x hF => ?_
  simp only [rule127_listRule115, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arctanh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arctanh (c * x) * b) ^ k1
      * (a + I.fn .arctanh (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arctanh (c * x) * b) ^ k1
      * (a + I.fn .arctanh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, hz1])
  have hp3 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arctanh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : b * c * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * d * ((k1 : 𝕜) + 1) = b * c * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H5)) (hn2)
  refine ⟨⟨⟨H7, hp2.1⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2.1⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FnDeriv.arctanh ic H7 rfl, fun _ => FnDeriv.ln lc H9 rfl⟩, ?_⟩
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  generalize eD4 : d + (-(c ^ 2 * d)) * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule127_listRule115_v2fractional_real :
    CRule.HoldsFX rule127_listRule115.heads rule127_listRule115 .real :=
  ⟨by simp [Supported, rule127_listRule115.heads], fun E _ =>
    rule127_listRule115_reduction (Laws.realWith E) (OrderLaws.realWith E) (LogCalc.realWith E)
      (invCalc_realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule127_listRule115_v2fractional_complex :
    CRule.HoldsFX rule127_listRule115.heads rule127_listRule115 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule127_listRule115.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule127_listRule115_reduction (Laws.offLog E) (OrderLaws.offLog E) (LogCalc.offLog E)
        (invCalc_offLog E)

end

end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule104_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule104.conditions rule104.body
      rule104.result rule104.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule104, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  have H : P.powDefined x m := by tauto
  have hx := L.pow.ne_zero _ _ H
  have H' : P.powDefined (d + e * x ^ 2) q := by tauto
  have h0 := L.pow.ne_zero _ _ H'
  simp only [L.dom_add_one, L.pow_add_one h0, L.dom_add_ofNat, L.pow_add_ofNat hx]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x m = W at *
  generalize P.pow (d + e * x ^ 2) q = U at *
  generalize P.pow (a + b * I.fn .arctanh (c * x)⁻¹) p = V at *
  field_simp
  ring

theorem rule104_fractional_real : rule104.HoldsF .real := rule104_linear Laws.real

theorem rule104_fractional_complex : rule104.HoldsF .complex := rule104_linear Laws.complex
/-- Two residuals eliminate or introduce a quadratic factor. -/
theorem rule104_real : rule104.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule104.conditions rule104.body rule104.result rule104.integrals
  intro env gs t source
  have hd := gs _ (show rule104.conditions[0]! ∈ rule104.conditions by simp [rule104])
  norm_num [rule104,Defined,eval,Interp.real,Cond.Holds] at hd
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rule104,Defined,eval,Interp.real,hq] at hs
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule104,Defined,eval,Interp.real,hq,hm] at hs
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule104,Defined,eval,Interp.real,hq,hm,hp] at hs
  have em := (intValue?_eq _ _).1 hm
  have eq := (intValue?_eq _ _).1 hq
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(2)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined Interp.real (Function.update env "x" z) rule104.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ (q < 0 → env "d"+env "e"*z^2 ≠ 0) := by
    norm_num [rule104,Defined,eval,Interp.real,hq,hm,hp,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule104,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [rule104,Defined,eval,Interp.real,hq,hp,hm,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule104,Defined,eval,Interp.real,recEnv,hd,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two]
  · have s₁ := slopes _ (show rule104.integrals[0]! ∈ rule104.integrals by simp [rule104])
    have s₂ := slopes _ (show rule104.integrals[1]! ∈ rule104.integrals by simp [rule104])
    norm_num [rule104,Defined,eval,Interp.real,recEnv,hm,hp,hq,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "d")⁻¹).add (s₂.const_mul (env "e"*(env "d")⁻¹)).neg).congr_deriv
    have qstep : (env "d"+env "e"*t^2)^(q+1) = (env "d"+env "e"*t^2)^q*(env "d"+env "e"*t^2) := by
      by_cases hz : env "d"+env "e"*t^2 = 0
      · rw [hz, mul_zero, zero_zpow _ (by have := mt hQ (not_not.2 hz); omega)]
      · exact zpow_add_one₀ hz q
    have mstep : t^(m : ℤ)*t^2 = t^(m+2 : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
    rw [qstep, ← mstep]
    field_simp [hd]
    ring

theorem rule120_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule120.conditions rule120.body
      rule120.result rule120.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule120, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rule120_fractional_real : rule120.HoldsF .real := rule120_linear Laws.real

theorem rule120_fractional_complex : rule120.HoldsF .complex := rule120_linear Laws.complex

end
end OSR.Rubi.S7_3_4
