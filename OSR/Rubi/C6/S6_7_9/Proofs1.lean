module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_9

section
open OSR OSR.Calculus Filter Topology

/-- The real sum-of-squares guard forces both coefficients to vanish. -/
theorem rule3_source_real : rule3_source.Holds .real := by
  intro env guards t dom
  have g := guards _ (show rule3_source.conditions[2]! ∈ rule3_source.conditions by simp [rule3_source])
  norm_num [rule3_source, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at g
  obtain ⟨ha,hb⟩ := Toolkit.zeroPair g
  have pt := dom.self_of_nhds
  exfalso
  simp [rule3_source, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, ha, hb] at pt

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_7_9_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r1_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9833
  description := "RUBI 6.7.9 #1"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:1" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#1"

/-- integration.rubi_6_7_9_r10 with non-degeneracy conditions (numerically checked) -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r10_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 9834
  description := "RUBI 6.7.9 #10"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:10" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#10"

/-- integration.rubi_6_7_9_r11 with non-degeneracy conditions (numerically checked) -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r11_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9835
  description := "RUBI 6.7.9 #11"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:11" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#11"

/-- integration.rubi_6_7_9_r12 with non-degeneracy conditions (numerically checked) -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r12_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9901
  description := "RUBI 6.7.9 #12"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:12" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#12"

/-- integration.rubi_6_7_9_r13 with non-degeneracy conditions (numerically checked) -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r13_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9902
  description := "RUBI 6.7.9 #13"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:13" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#13"

/-- integration.rubi_6_7_9_r14 with non-degeneracy conditions (numerically checked) -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r14_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9903
  description := "RUBI 6.7.9 #14"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:14" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#14"

/-- integration.rubi_6_7_9_r19 with non-degeneracy conditions (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r19_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9904
  description := "RUBI 6.7.9 #19"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:19" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#19"

/-- integration.rubi_6_7_9_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r2_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9905
  description := "RUBI 6.7.9 #2"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:2" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#2"

/-- integration.rubi_6_7_9_r20 with non-degeneracy conditions (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r20_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9906
  description := "RUBI 6.7.9 #20"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:20" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#20"

/-- integration.rubi_6_7_9_r23 with non-degeneracy conditions (numerically checked) -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r23_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9907
  description := "RUBI 6.7.9 #23"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:23" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#23"

/-- integration.rubi_6_7_9_r24 with non-degeneracy conditions (numerically checked) -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r24_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9908
  description := "RUBI 6.7.9 #24"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:24" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#24"

/-- integration.rubi_6_7_9_r25 with non-degeneracy conditions (numerically checked) -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r25_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9909
  description := "RUBI 6.7.9 #25"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:25" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#25"

/-- integration.rubi_6_7_9_r4 with non-degeneracy conditions (numerically checked) -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r4_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int 2) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12024
  description := "RUBI 6.7.9 #4"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:4" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#4"

/-- integration.rubi_6_7_9_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_6_7_9_r9_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 9921
  description := "RUBI 6.7.9 #9"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:9" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#9"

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

theorem rule8_real : rule8.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule8.conditions rule8.body rule8.result rule8.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule8, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule8, Defined, eval, Interp.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule8])
    simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rule8, Defined, eval, Interp.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  have hn1 : 1 < kn := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rule8])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.real] at h
    exact_mod_cast h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule8, Defined, eval, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule8, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule8, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    have hCne : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ kn - 2)
    have e1 : Real.sinh (env "c" + env "d" * t) ^ (kn - 2) = Real.sinh (env "c" + env "d" * t) ^ j := by rw [hj, zpow_natCast]
    have e2 : Real.sinh (env "c" + env "d" * t) ^ kn = Real.sinh (env "c" + env "d" * t) ^ j * Real.sinh (env "c" + env "d" * t) ^ 2 := by
      rw [show kn = ((j + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
    rw [e1, e2]
    generalize Real.sinh (env "c" + env "d" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sinh (env "c" + env "d" * t) = S at *
    generalize Real.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*P*env "a"*env "b") * hrel + (C*M*P) * hab

theorem rule8_complex : rule8.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule8.conditions rule8.body rule8.result rule8.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule8, Defined, eval, Interp.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule8, Defined, eval, Interp.complex, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule8])
    simp [Cond.Holds, Defined, eval, Interp.complex, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rule8, Defined, eval, Interp.complex, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [← hab]; ring)
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [hab]; ring)
    rw [this]; ring
  have hn1 : 1 < kn := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rule8])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule8, Defined, eval, Interp.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Complex.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule8, Defined, eval, recEnv, Interp.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule8, Defined, eval, recEnv, Interp.complex, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Complex.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ kn - 2)
    have e1 : Complex.sinh (env "c" + env "d" * t) ^ (kn - 2) = Complex.sinh (env "c" + env "d" * t) ^ j := by rw [hj, zpow_natCast]
    have e2 : Complex.sinh (env "c" + env "d" * t) ^ kn = Complex.sinh (env "c" + env "d" * t) ^ j * Complex.sinh (env "c" + env "d" * t) ^ 2 := by
      rw [show kn = ((j + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
    rw [e1, e2]
    generalize Complex.sinh (env "c" + env "d" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Complex.sinh (env "c" + env "d" * t) = S at *
    generalize Complex.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*P*env "a"*env "b") * hrel + (C*M*P) * hab

theorem rule16_real : rule16.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule16.conditions rule16.body rule16.result rule16.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule16, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule16, Defined, eval, Interp.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule16])
    simp [Cond.Holds, Defined, eval, Interp.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rule16, Defined, eval, Interp.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule16, Defined, eval, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule16, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule16, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    have hCne : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hB : Real.sinh (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all) | (trace_state; sorry)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.sinh (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sinh (env "c" + env "d" * t) = S at *
    generalize Real.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*env "a"*env "b"/P) * hrel + (C*M/P) * hab

theorem rule17_real : rule17.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule17.conditions rule17.body rule17.result rule17.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule17, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule17, Defined, eval, Interp.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : ¬ (env "a" ^ 2 + env "b" ^ 2 = 0) := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rule17])
    simpa [Cond.Holds, Defined, eval, Interp.real, i2, im1] using h
  have hD0 : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rule17, Defined, eval, Interp.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule17, Defined, eval, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule17, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule17, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule17, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    have hCne : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hB : Real.cosh (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all) | (trace_state; sorry)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.cosh (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sinh (env "c" + env "d" * t) = S at *
    generalize Real.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (M*env "b"^2/P) * hrel

theorem rule18_real : rule18.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule18.conditions rule18.body rule18.result rule18.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule18, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule18, Defined, eval, Interp.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : ¬ (env "a" ^ 2 + -env "b" ^ 2 = 0) := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule18])
    simpa [Cond.Holds, Defined, eval, Interp.real, i2, im1] using h
  have hD0 : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rule18, Defined, eval, Interp.real, i2, im1, hk_m, hk_n] at h
    first | tauto | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule18, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule18, Defined, eval, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule18, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at hw ⊢
    first | tauto | (trace_state; sorry)
  · simp only [rule18, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule18, Defined, eval, recEnv, Interp.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, Fn.sech, Fn.csch, Fn.coth, Real.tanh_eq_sinh_div_cosh] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.cosh_sq_sub_sinh_sq (env "c" + env "d" * t)
    have hCne : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hB : Real.sinh (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all) | (trace_state; sorry)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.sinh (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sinh (env "c" + env "d" * t) = S at *
    generalize Real.cosh (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "b"^2/P) * hrel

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

theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule19_nondegenerate.conditions rule19_nondegenerate.body
    rule19_nondegenerate.result rule19_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule19_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule19_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule19_nondegenerate.body →
      Real.sinh (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule19_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, Fn.csch] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.real, hkm, hkk, hm0, Fn.csch, (hD w hw).1,
          Real.sinh_eq_zero.not.mp (hD w hw).1]
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp [Defined, eval, Interp.real, hkm, en1, hm0, Toolkit.intValue_real_neg_one, Fn.csch, (hD w hw).1,
          Real.sinh_eq_zero.not.mp (hD w hw).1] at h ⊢
      exact h
  · filter_upwards with w
    simp [rule19_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkk, Fn.csch]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one, Fn.csch]
    have hfun : (fun w => eval Interp.real (recEnv env (rule19_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule19_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule19_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule19_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule19_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one, Fn.csch]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ0 : Real.sinh (env "c" + env "d" * t) ≠ 0 := (hD t hF.self_of_nhds).1
    have hD0 := (hD t hF.self_of_nhds).2
    have ek : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hZ0), sub_add_cancel]
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    generalize Real.sinh (env "c" + env "d" * t) = z at hZ0 hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule20_nondegenerate.conditions rule20_nondegenerate.body
    rule20_nondegenerate.result rule20_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule20_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule20_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule20_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule20_nondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule20_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, Fn.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Fn.sech]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one, Fn.sech] at h ⊢
      exact h
  · filter_upwards with w
    simp [rule20_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkk, Fn.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one, Fn.sech]
    have hfun : (fun w => eval Interp.real (recEnv env (rule20_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule20_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule20_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule20_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule20_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one, Fn.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hZ0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hD0 := hD t hF.self_of_nhds
    have ek : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) := by
      rw [← zpow_add_one₀ (inv_ne_zero hZ0), sub_add_cancel]
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    generalize Real.cosh (env "c" + env "d" * t) = z at hZ0 hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result rule1_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule1_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule1_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_nondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule1_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule1_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Real.sinh (env "c" + env "d" * t)) ^ k =
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Real.sinh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result rule1_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule1_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule1_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule1_nondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.complex, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule1_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule1_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Complex.sinh (env "c" + env "d" * t)) ^ k =
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Complex.sinh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule2_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule2_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule2_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Real.cosh (env "c" + env "d" * t)) ^ k =
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Real.cosh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule2_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule2_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule2_nondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, Interp.complex, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule2_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cosh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule2_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Complex.cosh (env "c" + env "d" * t)) ^ k =
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.cosh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Complex.cosh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
    rule14_nondegenerate.result rule14_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule14_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule14_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule14_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule14_nondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule14_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkk, hm0, hk0] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule14_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Real.sinh (env "c" + env "d" * t) * (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule14_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule14_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule14_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule14_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule14_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have ek : (Real.tanh (env "c" + env "d" * t)) ^ k =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    have hz0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule14_nondegenerate_complex : rule14_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
    rule14_nondegenerate.result rule14_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule14_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule14_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule14_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule14_nondegenerate.body →
      Complex.cosh (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule14_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.complex, hkm, hkk, hm0, hk0, hcw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one, hcw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule14_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Complex.sinh (env "c" + env "d" * t) * (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule14_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule14_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule14_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule14_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule14_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hct, hDt⟩ := hD t hF.self_of_nhds
    have ek : (Complex.tanh (env "c" + env "d" * t)) ^ k =
        (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.tanh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Complex.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
    rule13_nondegenerate.result rule13_nondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule13_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule13_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule13_nondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule13_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, Fn.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Fn.coth, huw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one, Fn.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule13_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkk, Fn.coth]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Real.cosh (env "c" + env "d" * t) * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one, Fn.coth]
    have hfun : (fun w => eval Interp.real (recEnv env (rule13_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule13_nondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule13_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule13_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule13_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one, Fn.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have ek : ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.tanh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    have hz0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hz1 : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule11_nondegenerate_real : rule11_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
    rule11_nondegenerate.result rule11_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule11_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule11_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule11_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule11_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule11_nondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule11_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule11_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t))⁻¹ * (Real.tanh (env "c" + env "d" * t)) ^ (k - 1)) t :=
        by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, en1, Fn.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t))⁻¹ * (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one, Fn.sech]
    have hfun : (fun w => eval Interp.real (recEnv env (rule11_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule11_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule11_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule11_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule11_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have ek : (Real.tanh (env "c" + env "d" * t)) ^ k =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    have hz0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule12_nondegenerate.conditions rule12_nondegenerate.body
    rule12_nondegenerate.result rule12_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule12_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule12_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule12_nondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule12_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one, Fn.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1, Fn.coth, huw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one, Fn.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule12_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t))⁻¹ *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, en1, Fn.coth, Fn.csch]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t))⁻¹ * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en1, Toolkit.intValue_real_neg_one, Fn.coth, Fn.csch]
    have hfun : (fun w => eval Interp.real (recEnv env (rule12_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule12_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule12_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule12_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule12_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one, Fn.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have ek : ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k =
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.tanh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = Q1
    have hz0 : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hz1 : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
    rule23_nondegenerate.result rule23_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule23_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule23_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule23_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule23_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule23_nondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, en1, hm0, hq0, hk1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule23_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ q *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ q * (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule23_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule23_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule23_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule23_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ q *
        (Real.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule23_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eB : (Real.sinh (env "c" + env "d" * t)) ^ (k) =
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule23_nondegenerate_complex : rule23_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
    rule23_nondegenerate.result rule23_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule23_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule23_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule23_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkq] at h'
    have h'' : (0 : ℝ) < q := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule23_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule23_nondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule23_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk, hm0, hq0, hk0,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.complex, hkm, hkq, en1, hm0, hq0, hk1, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule23_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ q *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, hkq, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ q *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, hkq, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule23_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule23_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule23_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule23_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cosh (env "c" + env "d" * t)) ^ q *
        (Complex.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule23_nondegenerate, eval, Interp.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eB : (Complex.sinh (env "c" + env "d" * t)) ^ (k) =
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cosh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) = QB
    generalize hE : env "a" + env "b" * Complex.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule24_nondegenerate.conditions rule24_nondegenerate.body
    rule24_nondegenerate.result rule24_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule24_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule24_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule24_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule24_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule24_nondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule24_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule24_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkq, en1, hm0, hq0, hk1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule24_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule24_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ q *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkq, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ q * (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule24_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule24_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule24_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule24_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ q *
        (Real.cosh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule24_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eB : (Real.cosh (env "c" + env "d" * t)) ^ (k) =
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule24_nondegenerate_complex : rule24_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule24_nondegenerate.conditions rule24_nondegenerate.body
    rule24_nondegenerate.result rule24_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule24_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Defined, eval, Interp.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule24_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule24_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule24_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkq] at h'
    have h'' : (0 : ℝ) < q := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule24_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule24_nondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule24_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk, hm0, hq0, hk0,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule24_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.complex, hkm, hkq, en1, hm0, hq0, hk1, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule24_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule24_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, hkq, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, hkq, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule24_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule24_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule24_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule24_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.cosh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule24_nondegenerate, eval, Interp.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eB : (Complex.cosh (env "c" + env "d" * t)) ^ (k) =
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.cosh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (q) = QA
    generalize (Complex.cosh (env "c" + env "d" * t)) ^ (k - 1) = QB
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule25_nondegenerate_real : rule25_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
    rule25_nondegenerate.result rule25_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule25_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule25_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule25_nondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule25_nondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule25_nondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, hkk, ep1, hm0, hk0, hq1, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule25_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (q - 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, hkk, ep1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (q - 1) * (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule25_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule25_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule25_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule25_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule25_nondegenerate, eval, Interp.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : (Real.sinh (env "c" + env "d" * t)) ^ (q) =
        (Real.sinh (env "c" + env "d" * t)) ^ (q - 1) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule25_nondegenerate_complex : rule25_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
    rule25_nondegenerate.result rule25_nondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule25_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule25_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule25_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkq] at h'
    have h'' : (0 : ℝ) < q := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule25_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule25_nondegenerate.body →
      Complex.cosh (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm, hkq, hkk, hm0, hq0, hk0,
        Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨hchw, hDw⟩ := hD w hw
      simp [Defined, eval, Interp.complex, hkm, hkk, ep1, hm0, hk0, hq1, Toolkit.intValue_complex_neg_one, hchw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule25_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.tanh (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, hkk, ep1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, hkk, ep1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule25_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule25_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule25_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule25_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ q *
        (Complex.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule25_nondegenerate, eval, Interp.complex, hkm, hkq, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hcht, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Complex.sinh (env "c" + env "d" * t)) ^ (q) =
        (Complex.sinh (env "c" + env "d" * t)) ^ (q - 1) *
        (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize (Complex.tanh (env "c" + env "d" * t)) ^ (k) = QB
    generalize hE : env "a" + env "b" * Complex.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
    rule9_nondegenerate.result rule9_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule9_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rule9_nondegenerate])
    have h' : (1 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule9_nondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, en2, hm0, hk2, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule9_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 2) * Real.sinh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, Interp.real, hkm, en2, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule9_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule9_nondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 + env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rule9_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      ring
    have hEF : eval Interp.real (Function.update env "x" t) rule9_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule9_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Real.cosh (env "c" + env "d" * t)) ^ k =
        (Real.cosh (env "c" + env "d" * t)) ^ (k - 2) * (Real.cosh (env "c" + env "d" * t)) ^ 2 :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Real.cosh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
    rule9_nondegenerate.result rule9_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (1 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule9_nondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, Interp.complex, hkm, en2, hm0, hk2, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule9_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2) *
        Complex.sinh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, Interp.complex, hkm, en2, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule9_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule9_nondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 + env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rule9_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      ring
    have hEF : eval Interp.complex (Function.update env "x" t) rule9_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cosh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rule9_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Complex.cosh (env "c" + env "d" * t)) ^ k =
        (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2) *
        (Complex.cosh (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.cosh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Complex.cosh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cosh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Complex.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
    rule10_nondegenerate.result rule10_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule10_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rule10_nondegenerate])
    have h' : (1 : ℝ) < env "n" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule10_nondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule10_nondegenerate, Defined, eval, Interp.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, Interp.real, hkm, en2, hm0, hk2, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule10_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) * Real.cosh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, Interp.real, hkm, en2, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule10_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule10_nondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 - env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rule10_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      ring
    have hEF : eval Interp.real (Function.update env "x" t) rule10_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule10_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Real.sinh (env "c" + env "d" * t)) ^ k =
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) * (Real.sinh (env "c" + env "d" * t)) ^ 2 :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Real.sinh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rule10_nondegenerate_complex : rule10_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
    rule10_nondegenerate.result rule10_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule10_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rule10_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkk] at h'
    have h'' : (1 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule10_nondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule10_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, Interp.complex, hkm, en2, hm0, hk2, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rule10_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rule10_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
        Complex.cosh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, Interp.complex, hkm, en2, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule10_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule10_nondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 - env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rule10_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      ring
    have hEF : eval Interp.complex (Function.update env "x" t) rule10_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule10_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Complex.sinh (env "c" + env "d" * t)) ^ k =
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
        (Complex.sinh (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Complex.sinh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem coshE_R (x : ℝ) : Real.cosh x = (Real.exp x + (Real.exp x)⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_neg]

theorem sinhE_R (x : ℝ) : Real.sinh x = (Real.exp x - (Real.exp x)⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg]

theorem coshE_C (x : ℂ) : Complex.cosh x = (Complex.exp x + (Complex.exp x)⁻¹) / 2 := by
  rw [← Complex.exp_neg]; linear_combination (1 / 2 : ℂ) * Complex.two_cosh x

theorem sinhE_C (x : ℂ) : Complex.sinh x = (Complex.exp x - (Complex.exp x)⁻¹) / 2 := by
  rw [← Complex.exp_neg]; linear_combination (1 / 2 : ℂ) * Complex.two_sinh x

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
    rule4_nondegenerate.result rule4_nondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1))
      (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hpm : env "a" = env "b" ∨ env "a" = -env "b" := by
    have : (env "a" - env "b") * (env "a" + env "b") = 0 := by linear_combination hab
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m")
    (.int 1))) (.int 0)) (by simp [rule4_nondegenerate])
  have hb : env "b" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hm1 : env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule4_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hm1' : ¬ m + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule4_nondegenerate.body →
      env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule4_nondegenerate, Defined, eval, Interp.real, hkm, hm0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  have hDE : ∀ w, env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 →
      env "a" + env "b" * Real.exp (env "c" + env "d" * w) ≠ 0 := by
    intro w hw h
    apply hw
    rcases hpm with ha | ha <;> rw [ha] at h ⊢
    · have h1 : Real.exp (env "c" + env "d" * w) = -1 :=
        mul_left_cancel₀ hb (show env "b" * Real.exp (env "c" + env "d" * w) = env "b" *
            (-1) by linear_combination h)
      rw [coshE_R, h1]
      norm_num
    · have h1 : Real.exp (env "c" + env "d" * w) = 1 :=
        mul_left_cancel₀ hb (show env "b" * Real.exp (env "c" + env "d" * w) = env "b" *
            1 by linear_combination h)
      rw [coshE_R, h1]
      norm_num
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hEw := hDE w (hD w hw)
    simp [Defined, eval, Interp.real, hkm, hm0, Toolkit.intValue_real_neg_one, hEw]
  · filter_upwards with w
    simp [rule4_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, em1, hm1', hb, hf, hm1]
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m * Real.exp (env "c" + env "d" * t) *
        (env "a" + env "b" * Real.exp (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule4_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule4_nondegenerate.result) = fun w => -(env "e" + env "f" * w) ^ (m + 1) *
        ((env "b")⁻¹ * (env "f")⁻¹ * (env "m" + 1)⁻¹) + 2 * Φ "I1" w := by
      funext w
      simp [rule4_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, em1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.real (Function.update env "x" t) rule4_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * Real.sinh (env "c" + env "d" * t) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule4_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    have hPp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (Or.inr (by omega))) hPd
    refine ((hPp.neg.mul_const _).add (hΦ'.const_mul 2)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hDt := hD t hF.self_of_nhds
    have hEt := hDE t hDt
    rw [(intValue?_eq _ _).1 hkm] at hm1 ⊢
    push_cast
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize hC : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Cz at hDt ⊢
    generalize hA : env "a" + env "b" * Real.exp (env "c" + env "d" * t) = Az at hEt ⊢
    field_simp
    rw [← hC, ← hA, sinhE_R, coshE_R]
    have hE := Real.exp_ne_zero (env "c" + env "d" * t)
    generalize Real.exp (env "c" + env "d" * t) = E at hE ⊢
    field_simp
    rcases hpm with ha | ha <;> rw [ha] <;> ring

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
    rule4_nondegenerate.result rule4_nondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1))
      (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hpm : env "a" = env "b" ∨ env "a" = -env "b" := by
    have : (env "a" - env "b") * (env "a" + env "b") = 0 := by linear_combination hab
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m")
    (.int 1))) (.int 0)) (by simp [rule4_nondegenerate])
  have hb : env "b" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hm1 : env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule4_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hm1' : ¬ m + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule4_nondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rule4_nondegenerate, Defined, eval, Interp.complex, hkm, hm0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  have hDE : ∀ w, env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 →
      env "a" + env "b" * Complex.exp (env "c" + env "d" * w) ≠ 0 := by
    intro w hw h
    apply hw
    rcases hpm with ha | ha <;> rw [ha] at h ⊢
    · have h1 : Complex.exp (env "c" + env "d" * w) = -1 :=
        mul_left_cancel₀ hb (show env "b" * Complex.exp (env "c" + env "d" * w) = env "b" *
            (-1) by linear_combination h)
      rw [coshE_C, h1]
      norm_num
    · have h1 : Complex.exp (env "c" + env "d" * w) = 1 :=
        mul_left_cancel₀ hb (show env "b" * Complex.exp (env "c" + env "d" * w) = env "b" *
            1 by linear_combination h)
      rw [coshE_C, h1]
      norm_num
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hEw := hDE w (hD w hw)
    simp [Defined, eval, Interp.complex, hkm, hm0, Toolkit.intValue_complex_neg_one, hEw]
  · filter_upwards with w
    simp [rule4_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, em1, hm1', hb, hf, hm1]
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        Complex.exp (env "c" + env "d" * t) *
        (env "a" + env "b" * Complex.exp (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule4_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule4_nondegenerate.result) = fun w => -(env "e" + env "f" * w) ^ (m + 1) *
        ((env "b")⁻¹ * (env "f")⁻¹ * (env "m" + 1)⁻¹) + 2 * Φ "I1" w := by
      funext w
      simp [rule4_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, em1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.complex (Function.update env "x" t) rule4_nondegenerate.body =
        (env "e" + env "f" * t) ^ m * Complex.sinh (env "c" + env "d" * t) *
        (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rule4_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    have hPp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (Or.inr (by omega))) hPd
    refine ((hPp.neg.mul_const _).add (hΦ'.const_mul 2)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hDt := hD t hF.self_of_nhds
    have hEt := hDE t hDt
    rw [(intValue?_eq _ _).1 hkm] at hm1 ⊢
    push_cast
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize hC : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Cz at hDt ⊢
    generalize hA : env "a" + env "b" * Complex.exp (env "c" + env "d" * t) = Az at hEt ⊢
    field_simp
    rw [← hC, ← hA, sinhE_C, coshE_C]
    have hE := Complex.exp_ne_zero (env "c" + env "d" * t)
    generalize Complex.exp (env "c" + env "d" * t) = E at hE ⊢
    field_simp
    rcases hpm with ha | ha <;> rw [ha] <;> ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #8: splitting into two integrals. -/
theorem rubi679r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule8.conditions
      rule8.body rule8.result
      rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, hl1, he1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (c + d * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (c + d * t)) (n + (-2)) = P.pow (I.fn Op1.sinh (c + d * t)) n /
    (I.fn Op1.sinh (c + d * t)) ^ 2 := by
    rw [K.pow_shift hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 h2 hp1
  generalize P.pow (I.fn Op1.sinh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rule8_fractional_real : rule8.HoldsF .real :=
  rubi679r8_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  rubi679r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 6.7.9 #16: splitting into two integrals. -/
theorem rubi679r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions
      rule16.body rule16.result
      rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.csch (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcoth := hb2.mono fun x h => fc.coth_of _ (fc.csch_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.csch (c + d * t)) (n + 2) = P.pow (I.fn Op1.csch (c + d * t)) n *
    (I.fn Op1.csch (c + d * t)) ^ 2 :=
    K.pow_shift hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.csch (c + d * t)) (n + 1) = P.pow (I.fn Op1.csch (c + d * t)) n *
    (I.fn Op1.csch (c + d * t)) ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow ((I.fn Op1.sinh (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.fn Op1.sinh (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.fn Op1.sinh (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rule16_fractional_real : rule16.HoldsF .real :=
  rubi679r16_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rubi679r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.9 #7: splitting into two integrals. -/
theorem rubi679r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body rule7.result
      rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, hl1, he1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (c + d * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (c + d * t)) (n + (-2)) = P.pow (I.fn Op1.cosh (c + d * t)) n /
    (I.fn Op1.cosh (c + d * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (I.fn Op1.cosh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rule7_fractional_real : rule7.HoldsF .real :=
  rubi679r7_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  rubi679r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 6.7.9 #15: splitting into two integrals. -/
theorem rubi679r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (c + d * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sech (c + d * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdftanh := hbb.mono fun x h => fc.tanh_of _ (fc.sech_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sech (c + d * t)) (n + 2) = P.pow (I.fn Op1.sech (c + d * t)) n *
    (I.fn Op1.sech (c + d * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sech (c + d * t)) (n + 1) = P.pow (I.fn Op1.sech (c + d * t)) n *
    (I.fn Op1.sech (c + d * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow ((I.fn Op1.cosh (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.fn Op1.cosh (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.fn Op1.cosh (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hz5 : a + b * sh1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi679r15_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi679r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

end OSR.Rubi.S6_7_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S6_7_9.rule1_listRule1_complex : OSR.Rubi.S6_7_9.rule1_listRule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule1_listRule1, OSR.Rubi.S6_7_9.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule1_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule1_listRule1_real : OSR.Rubi.S6_7_9.rule1_listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule1_listRule1, OSR.Rubi.S6_7_9.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule1_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule10_complex : OSR.Rubi.S6_7_9.rule10.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule10_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S6_7_9.rule10, OSR.Rubi.S6_7_9.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule10])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule10])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_9.rule10_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule10_real : OSR.Rubi.S6_7_9.rule10.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule10_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S6_7_9.rule10, OSR.Rubi.S6_7_9.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule10])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule10])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_9.rule10_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule11_listRule11_real : OSR.Rubi.S6_7_9.rule11_listRule11.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule11_listRule11, OSR.Rubi.S6_7_9.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule11_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule12_listRule12_real : OSR.Rubi.S6_7_9.rule12_listRule12.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule12_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule12_listRule12, OSR.Rubi.S6_7_9.rule12_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule12_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule13_real : OSR.Rubi.S6_7_9.rule13.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule13, OSR.Rubi.S6_7_9.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule13_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule14_listRule14_complex : OSR.Rubi.S6_7_9.rule14_listRule14.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule14_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule14_listRule14, OSR.Rubi.S6_7_9.rule14_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule14_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule14_listRule14_real : OSR.Rubi.S6_7_9.rule14_listRule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule14_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule14_listRule14, OSR.Rubi.S6_7_9.rule14_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule14_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule19_listRule19_real : OSR.Rubi.S6_7_9.rule19_listRule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule19_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule19_listRule19, OSR.Rubi.S6_7_9.rule19_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule19_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule2_listRule2_complex : OSR.Rubi.S6_7_9.rule2_listRule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule2_listRule2, OSR.Rubi.S6_7_9.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule2_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule2_listRule2_real : OSR.Rubi.S6_7_9.rule2_listRule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule2_listRule2, OSR.Rubi.S6_7_9.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule2_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule20_listRule20_real : OSR.Rubi.S6_7_9.rule20_listRule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule20_listRule20, OSR.Rubi.S6_7_9.rule20_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule20_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule23_listRule23_complex : OSR.Rubi.S6_7_9.rule23_listRule23.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule23_listRule23, OSR.Rubi.S6_7_9.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule23_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule23_listRule23_real : OSR.Rubi.S6_7_9.rule23_listRule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule23_listRule23, OSR.Rubi.S6_7_9.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule23_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule24_complex : OSR.Rubi.S6_7_9.rule24.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule24, OSR.Rubi.S6_7_9.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule24_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule24_real : OSR.Rubi.S6_7_9.rule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule24, OSR.Rubi.S6_7_9.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule24_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule25_listRule25_complex : OSR.Rubi.S6_7_9.rule25_listRule25.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule25_listRule25, OSR.Rubi.S6_7_9.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule25_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule25_listRule25_real : OSR.Rubi.S6_7_9.rule25_listRule25.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S6_7_9.rule25_listRule25, OSR.Rubi.S6_7_9.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S6_7_9.rule25_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule4_complex : OSR.Rubi.S6_7_9.rule4.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_9.rule4, OSR.Rubi.S6_7_9.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S6_7_9.rule4])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule4])
      have h2 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule4])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule4])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_9.rule4_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule4_real : OSR.Rubi.S6_7_9.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_7_9.rule4, OSR.Rubi.S6_7_9.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S6_7_9.rule4])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule4])
      have h2 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule4])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule4])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_9.rule4_nondegenerate_real

theorem OSR.Rubi.S6_7_9.rule9_complex : OSR.Rubi.S6_7_9.rule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S6_7_9.rule9_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S6_7_9.rule9, OSR.Rubi.S6_7_9.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_7_9.rule9_nondegenerate_complex

theorem OSR.Rubi.S6_7_9.rule9_real : OSR.Rubi.S6_7_9.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_7_9.rule9_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S6_7_9.rule9, OSR.Rubi.S6_7_9.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule9])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_7_9.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_7_9.rule9_nondegenerate_real
