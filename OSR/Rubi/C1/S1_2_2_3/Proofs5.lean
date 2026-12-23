module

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
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.C1.S1_2_3_1.Stated
public import OSR.Rubi.C1.S1_2_3_6.Stated
public import OSR.Rubi.C1.S1_3_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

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

/-- integration.rubi_1_2_2_3_r39 with non-degeneracy conditions (numerically checked) -/
def listRule39_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_3_r39_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.app2 .add (.var "q") (.int 2))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)]
  priority := 12111
  description := "RUBI 1.2.2.3 #39"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#39"

/-- integration.rubi_1_2_2_3_r40 with non-degeneracy conditions (numerically checked) -/
def listRule40_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_3_r40_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "c")) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["a", "c", "d", "e", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)]
  priority := 12130
  description := "RUBI 1.2.2.3 #40"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#40"

/-- rubi_1_2_2_3_r8 with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def listRule8_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_3_r8_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9034
  description := "rubi_1_2_2_3_r8 with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#8"

/-- rubi_1_2_2_3_r7 with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def listRule7_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_3_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9067
  description := "rubi_1_2_2_3_r7 with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#7"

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
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_five
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

set_option maxHeartbeats 1800000 in
theorem listRule39_nondegenerate_real : listRule39_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule39_nondegenerate.conditions listRule39_nondegenerate.body listRule39_nondegenerate.result listRule39_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (listRule39_nondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | kq
  · have ht := hF.self_of_nhds
    simp [listRule39_nondegenerate, Defined, eval, Interp.real, hq] at ht
  have hqcast : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hq
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc2 := hcs (.gt (.int (-1)) (.var "q")) (by simp [listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc3
  have ht := hF.self_of_nhds
  simp [listRule39_nondegenerate, Defined, eval, Interp.real, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "b" * t^2 + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkq : kq < -1 := by exact_mod_cast hc2
  have hX : env "d" + env "e"*t^2 ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [listRule39_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hqcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [Toolkit.real_zpow_add_one_of (x := env "d" + env "e" * t^2) (m := kq) (by assumption)]
  generalize (env "d" + env "e" * t^2) ^ kq = P
  generalize Real.sqrt (env "a" + env "b" * t^2 + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  ring_nf
  simp only [hsQ]
  ring1

set_option maxHeartbeats 1800000 in
theorem listRule40_nondegenerate_real : listRule40_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule40_nondegenerate.conditions listRule40_nondegenerate.body listRule40_nondegenerate.result listRule40_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (listRule40_nondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | kq
  · have ht := hF.self_of_nhds
    simp [listRule40_nondegenerate, Defined, eval, Interp.real, hq] at ht
  have hqcast : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hq
  have hc1 := hcs (.gt (.int (-1)) (.var "q")) (by simp [listRule40_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc1
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [listRule40_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc2
  have ht := hF.self_of_nhds
  simp [listRule40_nondegenerate, Defined, eval, Interp.real, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkq : kq < -1 := by exact_mod_cast hc1
  have hX : env "d" + env "e"*t^2 ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [listRule40_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hqcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [Toolkit.real_zpow_add_one_of (x := env "d" + env "e" * t^2) (m := kq) (by assumption)]
  generalize (env "d" + env "e" * t^2) ^ kq = P
  generalize Real.sqrt (env "a" + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **listRule7_nondegenerate** with `d ≠ 0` and `e ≠ 0`: the quartic factors as `(d + e x²) (a/d + c x²/e)`. -/
theorem rubi1223r7Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule7_nondegenerate.conditions listRule7_nondegenerate.body listRule7_nondegenerate.result listRule7_nondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = (env "d" + env "e" * w ^ 2) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ 2 - env "b" * w ^ 2 * env "e" * (env "e")⁻¹) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ 2 - env "b" * w ^ 2) * hei - env "a" * hdi - env "c" * w ^ 4 * hei
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule7_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule7_nondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule7_nondegenerate.body →
      (k < 0 → (env "d" + env "e" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [listRule7_nondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, Toolkit.toInt_four] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he]
    refine ⟨fun hkq hD0 => ?_, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [listRule7_nondegenerate, Defined, eval, recEnv]
  · simp only [listRule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule7_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule7_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [listRule7_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule7_nondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four]
    have hz : (env "d" + env "e" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ 2) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow, zpow_add' hz]
    ring

theorem listRule7_nondegenerate_real : listRule7_nondegenerate.Holds .real :=
  rubi1223r7Nondeg_holds Interp.real

theorem listRule7_nondegenerate_complex : listRule7_nondegenerate.Holds .complex :=
  rubi1223r7Nondeg_holds Interp.complex

/-- **listRule8_nondegenerate** with `d ≠ 0` and `e ≠ 0`: the quartic factors as `(d + e x²) (a/d + c x²/e)`. -/
theorem rubi1223r8Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule8_nondegenerate.conditions listRule8_nondegenerate.body listRule8_nondegenerate.result listRule8_nondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [listRule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [listRule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule8_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "c" * w ^ 4) = (env "d" + env "e" * w ^ 2) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ 2) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ 2) * hei - env "a" * hdi - env "c" * w ^ 4 * hei
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule8_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule8_nondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule8_nondegenerate.body →
      (k < 0 → (env "d" + env "e" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [listRule8_nondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, Toolkit.toInt_four] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he]
    refine ⟨fun hkq hD0 => ?_, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [listRule8_nondegenerate, Defined, eval, recEnv]
  · simp only [listRule8_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule8_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule8_nondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [listRule8_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule8_nondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, Toolkit.toInt_four]
    have hz : (env "d" + env "e" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ 2) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow, zpow_add' hz]
    ring

theorem listRule8_nondegenerate_real : listRule8_nondegenerate.Holds .real :=
  rubi1223r8Nondeg_holds Interp.real

theorem listRule8_nondegenerate_complex : listRule8_nondegenerate.Holds .complex :=
  rubi1223r8Nondeg_holds Interp.complex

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

/-- 1.2.2.3 #55 fails over `ℝ` at `p = 5 / 2`, `q = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule112_fractional_counterexample_real : ¬rule112.HoldsF .real := by
  intro h
  have hΦ := Toolkit.residual_integral_defined rule112 h
    (fun s => if s = "p" then 5 / 2 else if s = "q" then -3 else 1)
    (by real_defined [rule112, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule112, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
  real_defined [rule112, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational]
    at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #53: rewriting as the same integral. -/
theorem rubi1223r53_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule110.conditions
      rule110.body rule110.result
      rule110.integrals := by
  intro env hcs t hF
  simp [rule110, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule110_fractional_real : rule110.HoldsF .real :=
  rubi1223r53_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule110_fractional_complex : rule110.HoldsF .complex :=
  rubi1223r53_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #54: rewriting as the same integral. -/
theorem rubi1223r54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule111.conditions
      rule111.body rule111.result
      rule111.integrals := by
  intro env hcs t hF
  simp [rule111, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule111_fractional_real : rule111.HoldsF .real :=
  rubi1223r54_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule111_fractional_complex : rule111.HoldsF .complex :=
  rubi1223r54_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #56: rewriting as the same integral. -/
theorem rubi1223r56_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule113.conditions
      rule113.body rule113.result
      rule113.integrals := by
  intro env _ t hF
  simp [rule113, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule113_fractional_real : rule113.HoldsF .real :=
  rubi1223r56_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule113_fractional_complex : rule113.HoldsF .complex :=
  rubi1223r56_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #57: rewriting as the same integral. -/
theorem rubi1223r57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule114.conditions
      rule114.body rule114.result
      rule114.integrals := by
  intro env _ t hF
  simp [rule114, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rule114_fractional_real : rule114.HoldsF .real :=
  rubi1223r57_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule114_fractional_complex : rule114.HoldsF .complex :=
  rubi1223r57_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.3 #37: splitting into two integrals. -/
theorem rubi1223r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule37.conditions
      listRule37.body listRule37.result
      listRule37.integrals := by
  intro env hcs t hF
  simp [listRule37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem listRule37_fractional_real : listRule37.HoldsF .real :=
  rubi1223r37_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule37_fractional_complex : listRule37.HoldsF .complex :=
  rubi1223r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #38: splitting into two integrals. -/
theorem rubi1223r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule38.conditions
      listRule38.body listRule38.result
      listRule38.integrals := by
  intro env hcs t hF
  simp [listRule38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem listRule38_fractional_real : listRule38.HoldsF .real :=
  rubi1223r38_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule38_fractional_complex : listRule38.HoldsF .complex :=
  rubi1223r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1223r33` with the condition `e ≠ 0`. -/
def listRule33_nondegenerate : CRule :=
  { listRule33 with
    id := listRule33.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #33: splitting into two integrals. -/
theorem rubi1223r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule33_nondegenerate.conditions
      listRule33_nondegenerate.body
        listRule33_nondegenerate.result
      listRule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule33_nondegenerate, listRule33, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem listRule33_nondegenerate_fractional_real : listRule33_nondegenerate.HoldsF .real
  :=
  rubi1223r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule33_nondegenerate_fractional_complex : listRule33_nondegenerate.HoldsF
  .complex :=
  rubi1223r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1223r32` with the condition `e ≠ 0`. -/
def listRule32_nondegenerate : CRule :=
  { listRule32 with
    id := listRule32.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #32: splitting into two integrals. -/
theorem rubi1223r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule32_nondegenerate.conditions
      listRule32_nondegenerate.body
        listRule32_nondegenerate.result
      listRule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule32_nondegenerate, listRule32, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem listRule32_nondegenerate_fractional_real : listRule32_nondegenerate.HoldsF .real
  :=
  rubi1223r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule32_nondegenerate_fractional_complex : listRule32_nondegenerate.HoldsF
  .complex :=
  rubi1223r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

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

omit [CharZero 𝕜] in
/-- 1.2.2.3 #7: `a + b x^2 + c x^4 = (d + e x^2) (a / d + c x^2 / e)` when
`c d^2 - b d e + a e^2 = 0`. -/
theorem rubi1223r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule7_nondegenerate.conditions
      listRule7_nondegenerate.body
      listRule7_nondegenerate.result listRule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨-, hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hD, hA⟩ := hF
  have eA (x : 𝕜) : a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * hrel
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ K.ne_zero _ _ h)
  refine ⟨⟨hD.mono fun x h => add_comm q (k : 𝕜) ▸ K.defined_add_int k h,
    ⟨Or.inl hd, Or.inl he⟩, hA'.mono fun x h => K.int_defined _ k h.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [add_comm (k : 𝕜) q, K.pow_add_int _ _ _ hA'.self_of_nhds.1, eA t]
  simp only [K.pow_int, mul_zpow]
  ring

theorem listRule7_nondegenerate_fractional_real : listRule7_nondegenerate.HoldsF .real :=
  rubi1223r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule7_nondegenerate_fractional_complex : listRule7_nondegenerate.HoldsF .complex :=
  rubi1223r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #8: the same with `b = 0`. -/
theorem rubi1223r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule8_nondegenerate.conditions
      listRule8_nondegenerate.body
      listRule8_nondegenerate.result listRule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hD, hA⟩ := hF
  have eA (x : 𝕜) : a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * hrel
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ K.ne_zero _ _ h)
  refine ⟨⟨hD.mono fun x h => add_comm q (k : 𝕜) ▸ K.defined_add_int k h,
    ⟨Or.inl hd, Or.inl he⟩, hA'.mono fun x h => K.int_defined _ k h.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [add_comm (k : 𝕜) q, K.pow_add_int _ _ _ hA'.self_of_nhds.1, eA t]
  simp only [K.pow_int, mul_zpow]
  ring

theorem listRule8_nondegenerate_fractional_real : listRule8_nondegenerate.HoldsF .real :=
  rubi1223r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule8_nondegenerate_fractional_complex : listRule8_nondegenerate.HoldsF .complex :=
  rubi1223r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #92: the square root of the quartic is a product of two square roots. -/
theorem listRule92_fractional_real : listRule92.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule92.conditions
    listRule92.body listRule92.result
      listRule92.integrals
  intro env hcs t hF
  simp [listRule92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => Toolkit.quartic_factor_signs hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule41_reduction [CharZero 𝕜] [CompleteSpace 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule41.conditions listRule41.body listRule41.result
        listRule41.integrals := by
  refine L.reduction_near (derivative% listRule41) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule41, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : b ^ 2 - 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn3 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := fun h => rootEdge_quartic E (a := a) (b := b) (c := c) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) H3 hn2
          (by linear_combination 1 * h)
  have hn4 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  have hn7 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H8 hn4)) (hn6)
  have hn8 : 2 * d * (d + e * x ^ 2) ≠ 0 := by
    rw [show 2 * d * (d + e * x ^ 2) = 2 * d * (d + e * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn6)
  refine ⟨⟨⟨H8, (L.root_ne H8 hn4)⟩, H8, hn7⟩, ⟨⟨⟨⟨H8, hn8⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (pow_ne_zero _ (H7))⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (pow_ne_zero _ (H7))⟩, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne H8 hn4)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X1 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule41_fractional_real : listRule41.HoldsF .real := listRule41_reduction Laws.real .real

theorem listRule41_fractional_complex : listRule41.HoldsF .complex :=
    listRule41_reduction Laws.complex .complex

theorem listRule42_reduction [CharZero 𝕜] [CompleteSpace 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule42.conditions listRule42.body listRule42.result
        listRule42.integrals := by
  refine L.reduction_near (derivative% listRule42) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule42, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  have hn2 : a + c * x ^ 4 ≠ 0 := fun h => rootEdge_quartic E (a := a) (b := 0) (c := c) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) H2 hn1
          (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 4 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : d + e * x ^ 2 ≠ 0 := fun h => H7 (by linear_combination (d + e * x ^ 2) * h)
  have hn6 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H6 hn3)) (hn5)
  have hn7 : 2 * d * (d + e * x ^ 2) ≠ 0 := by
    rw [show 2 * d * (d + e * x ^ 2) = 2 * d * (d + e * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn5)
  refine ⟨⟨⟨H6, (L.root_ne H6 hn3)⟩, H6, hn6⟩, ⟨⟨⟨⟨H6, hn7⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ (H5))⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ (H5))⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne H6 hn3)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X1 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule42_fractional_real : listRule42.HoldsF .real := listRule42_reduction Laws.real .real

theorem listRule42_fractional_complex : listRule42.HoldsF .complex :=
    listRule42_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_3.listRule32_fractional_complex : OSR.Rubi.S1_2_2_3.listRule32.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.listRule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule32, OSR.Rubi.S1_2_2_3.listRule32_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule32_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.listRule32_fractional_real : OSR.Rubi.S1_2_2_3.listRule32.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.listRule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule32, OSR.Rubi.S1_2_2_3.listRule32_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule32_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_3.listRule33_fractional_complex : OSR.Rubi.S1_2_2_3.listRule33.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.listRule33_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule33, OSR.Rubi.S1_2_2_3.listRule33_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule33_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.listRule33_fractional_real : OSR.Rubi.S1_2_2_3.listRule33.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.listRule33_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule33, OSR.Rubi.S1_2_2_3.listRule33_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule33_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_3.listRule7_complex : OSR.Rubi.S1_2_2_3.listRule7.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_3.listRule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule7, OSR.Rubi.S1_2_2_3.listRule7_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule7_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_3.listRule7_fractional_complex : OSR.Rubi.S1_2_2_3.listRule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.listRule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule7, OSR.Rubi.S1_2_2_3.listRule7_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.listRule7_fractional_real : OSR.Rubi.S1_2_2_3.listRule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.listRule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule7, OSR.Rubi.S1_2_2_3.listRule7_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule7_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_3.listRule7_real : OSR.Rubi.S1_2_2_3.listRule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_3.listRule7_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule7, OSR.Rubi.S1_2_2_3.listRule7_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule7_nondegenerate_real

theorem OSR.Rubi.S1_2_2_3.listRule8_complex : OSR.Rubi.S1_2_2_3.listRule8.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_3.listRule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule8, OSR.Rubi.S1_2_2_3.listRule8_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule8_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_3.listRule8_fractional_complex : OSR.Rubi.S1_2_2_3.listRule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.listRule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule8, OSR.Rubi.S1_2_2_3.listRule8_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.listRule8_fractional_real : OSR.Rubi.S1_2_2_3.listRule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.listRule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule8, OSR.Rubi.S1_2_2_3.listRule8_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule8_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_3.listRule8_real : OSR.Rubi.S1_2_2_3.listRule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_3.listRule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.listRule8, OSR.Rubi.S1_2_2_3.listRule8_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.listRule8_nondegenerate_real
