module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_13.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_13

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

/-- rubi_4_1_13_r2 with NeQ[Multiply[4, c], 0] (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9036
  description := "rubi_4_1_13_r2 with NeQ[Multiply[4, c], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:2" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#2"

/-- rubi_4_1_13_r16 with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked) -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r16_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9037
  description := "rubi_4_1_13_r16 with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:16" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#16"

/-- rubi_4_1_13_r14 with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9052
  description := "rubi_4_1_13_r14 with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:14" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#14"

/-- rubi_4_1_13_r22 with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked) -/
def rule22_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r22_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9053
  description := "rubi_4_1_13_r22 with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:22" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#22"

/-- rubi_4_1_13_r1 with NeQ[Multiply[4, c], 0] (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9070
  description := "rubi_4_1_13_r1 with NeQ[Multiply[4, c], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:1" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#1"

/-- rubi_4_1_13_r15 with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked) -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r15_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9071
  description := "rubi_4_1_13_r15 with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:15" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#15"

/-- rubi_4_1_13_r20 with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9085
  description := "rubi_4_1_13_r20 with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:20" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#20"

/-- rubi_4_1_13_r13 with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r13_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9098
  description := "rubi_4_1_13_r13 with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:13" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#13"

/-- rubi_4_1_13_r21 with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked) -/
def rule21_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r21_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9099
  description := "rubi_4_1_13_r21 with NeQ[Multiply[e, Add[m, 1]], 0]; NeQ[Multiply[Power[e, 2], Add[m, 1]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:21" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#21"

/-- rubi_4_1_13_r19 with NeQ[Multiply[2, c], 0] (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9117
  description := "rubi_4_1_13_r19 with NeQ[Multiply[2, c], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:19" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#19"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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

/-- RUBI 4.1.13 #11 when 2 c ≠ 0 -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r11_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7020
  description := "RUBI 4.1.13 #11 when 2 c ≠ 0"
  provenance := Toolkit.Helpers.integrationRec37_migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:11" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#11"

/-- RUBI 4.1.13 #12 when 2 c ≠ 0 -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_4_1_13_r12_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7030
  description := "RUBI 4.1.13 #12 when 2 c ≠ 0"
  provenance := Toolkit.Helpers.integrationRec37_migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:12" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.13 #11** with `2 c ≠ 0`. -/
theorem rubi41_13r11Nondeg_holds (I : Interp 𝕜)
    (hcd : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivHoldsUnder I "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
      rule11_nondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [rule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0))
      (by simp [rule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) rule11_nondegenerate.result =
      -1 * env "e" * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ := by
    intro w
    simp [rule11_nondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [rule11_nondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) rule11_nondegenerate.result) =
        fun w => -1 * env "e" * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ from funext hE]
    have hq : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((hcd _).comp t hq).const_mul (-1 * env "e")).mul_const _).congr_deriv ?_
    have hB : eval I (Function.update env "x" t) rule11_nondegenerate.body =
        (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule11_nondegenerate, eval, Toolkit.toInt_two]
    rw [hB, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    generalize I.sin (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination (-S) * heq

theorem rule11_nondegenerate_real : rule11_nondegenerate.Holds .real :=
  rubi41_13r11Nondeg_holds Interp.real Real.hasDerivAt_cos

theorem rule11_nondegenerate_complex : rule11_nondegenerate.Holds .complex :=
  rubi41_13r11Nondeg_holds Interp.complex Complex.hasDerivAt_cos

/-- **4.1.13 #12** with `2 c ≠ 0`. -/
theorem rubi41_13r12Nondeg_holds (I : Interp 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) :
    AntiderivHoldsUnder I "x" rule12_nondegenerate.conditions rule12_nondegenerate.body
      rule12_nondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [rule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0))
      (by simp [rule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) rule12_nondegenerate.result =
      env "e" * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ := by
    intro w
    simp [rule12_nondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [rule12_nondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) rule12_nondegenerate.result) =
        fun w => env "e" * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ from funext hE]
    have hq : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((hs _).comp t hq).const_mul (env "e")).mul_const _).congr_deriv ?_
    have hB : eval I (Function.update env "x" t) rule12_nondegenerate.body =
        (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule12_nondegenerate, eval, Toolkit.toInt_two]
    rw [hB, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    generalize I.cos (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination (-S) * heq

theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real :=
  rubi41_13r12Nondeg_holds Interp.real Real.hasDerivAt_sin

theorem rule12_nondegenerate_complex : rule12_nondegenerate.Holds .complex :=
  rubi41_13r12Nondeg_holds Interp.complex Complex.hasDerivAt_sin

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

/-- **4.1.13 #1** with `4 c ≠ 0`: when `b² = 4 a c`, `(b + 2 c x)² / (4 c) = a + b x + c x²`. -/
theorem rubi4113r1Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule1_nondegenerate.conditions rule1_nondegenerate.body rule1_nondegenerate.result rule1_nondegenerate.integrals := by
  intro env hc t hF
  have h4c : 4 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hdisc : env "b" ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule1_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h4c' := h4c
  simp only [ne_eq, mul_eq_zero, not_or] at h4c'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact h4c' | simpa using h4c
  · exact Eventually.of_forall fun w => by simp [rule1_nondegenerate, Defined, eval, recEnv]
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ "x" w) rule1_nondegenerate.result) = Φ "I1" := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule1_nondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    congr 1
    have hu : 4 * env "c" * (4 * env "c")⁻¹ = 1 := mul_inv_cancel₀ h4c
    rw [mul_inv] at hu
    linear_combination (4⁻¹ * (env "c")⁻¹) * hdisc + (env "a" + env "b" * t + env "c" * t ^ 2) * hu

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real :=
  rubi4113r1Nondeg_holds Interp.real

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex :=
  rubi4113r1Nondeg_holds Interp.complex

/-- **4.1.13 #2** with `4 c ≠ 0`: when `b² = 4 a c`, `(b + 2 c x)² / (4 c) = a + b x + c x²`. -/
theorem rubi4113r2Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  intro env hc t hF
  have h4c : 4 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hdisc : env "b" ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule2_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h4c' := h4c
  simp only [ne_eq, mul_eq_zero, not_or] at h4c'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact h4c' | simpa using h4c
  · exact Eventually.of_forall fun w => by simp [rule2_nondegenerate, Defined, eval, recEnv]
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ "x" w) rule2_nondegenerate.result) = Φ "I1" := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule2_nondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    congr 1
    have hu : 4 * env "c" * (4 * env "c")⁻¹ = 1 := mul_inv_cancel₀ h4c
    rw [mul_inv] at hu
    linear_combination (4⁻¹ * (env "c")⁻¹) * hdisc + (env "a" + env "b" * t + env "c" * t ^ 2) * hu

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real :=
  rubi4113r2Nondeg_holds Interp.real

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex :=
  rubi4113r2Nondeg_holds Interp.complex

/-- **4.1.13 #13**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi4113r13Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule13_nondegenerate.conditions rule13_nondegenerate.body rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  intro env hc t hF
  have hcnd : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule13_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rule13_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule13_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rule13_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
    first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rule13_nondegenerate, Defined, eval, recEnv, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | (trace_state; sorry)
  · simp only [rule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule13_nondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule13_nondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule13_nondegenerate.integrals.map (·.1)) Φ "x" w) rule13_nondegenerate.result) =
        fun w => (-1 * env "e") * (env "d" + env "e" * w) ^ (k - 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u + env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I1" w := by
      funext w
      simp [rule13_nondegenerate, eval, recEnv, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hCd).mul_const u |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) * ((env "d" + env "e" * t) * hu - u * hcnd)

theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real :=
  rubi4113r13Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule13_nondegenerate_complex : rule13_nondegenerate.Holds .complex :=
  rubi4113r13Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #14**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi4113r14Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  intro env hc t hF
  have hcnd : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule14_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rule14_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rule14_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule14_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rule14_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
    first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rule14_nondegenerate, Defined, eval, recEnv, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | (trace_state; sorry)
  · simp only [rule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 2) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule14_nondegenerate.body = (env "d" + env "e" * t) ^ k * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule14_nondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule14_nondegenerate.integrals.map (·.1)) Φ "x" w) rule14_nondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k - 1) * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * u + -1 * env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I1" w := by
      funext w
      simp [rule14_nondegenerate, eval, recEnv, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hSd).mul_const u |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) * ((env "d" + env "e" * t) * hu - u * hcnd)

theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real :=
  rubi4113r14Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule14_nondegenerate_complex : rule14_nondegenerate.Holds .complex :=
  rubi4113r14Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #19**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi4113r19Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rule19_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule19_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rule19_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rule19_nondegenerate, Defined, eval, recEnv, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | (trace_state; sorry)
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k - 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule19_nondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule19_nondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule19_nondegenerate.integrals.map (·.1)) Φ "x" w) rule19_nondegenerate.result) =
        fun w => (-1 * env "e") * (env "d" + env "e" * w) ^ (k - 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u + -1 * (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u * Φ "I1" w + env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I2" w := by
      funext w
      simp [rule19_nondegenerate, eval, recEnv, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hCd).mul_const u |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "d" + env "e" * t)) * hu

theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real :=
  rubi4113r19Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule19_nondegenerate_complex : rule19_nondegenerate.Holds .complex :=
  rubi4113r19Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #20**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi4113r20Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule20_nondegenerate.conditions rule20_nondegenerate.body rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env hc t hF
  have hW : 2 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rule20_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [rule20_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule20_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rule20_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e1', e2, e2', Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      have hW' := hW
      simp only [ne_eq, mul_eq_zero, not_or] at hW'
      simp [rule20_nondegenerate, Defined, eval, recEnv, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact hW' | exact fun h' => absurd h' (by omega) | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | (trace_state; sorry)
  · simp only [rule20_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k - 2) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e1', e2, e2', Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule20_nondegenerate.body = (env "d" + env "e" * t) ^ k * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule20_nondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u := (2 * env "c")⁻¹ with hu_def
    have hu : 2 * env "c" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule20_nondegenerate.integrals.map (·.1)) Φ "x" w) rule20_nondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k - 1) * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * u + -1 * (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u * Φ "I1" w + -1 * env "e" ^ 2 * (env "m" + -1 * 1) * u * Φ "I2" w := by
      funext w
      simp [rule20_nondegenerate, eval, recEnv, e1, e1', e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hz : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ hz) hlin).const_mul _).mul hSd).mul_const u |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    clear_value u
    simp only [h_m] at hu ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "d" + env "e" * t)) * hu

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real :=
  rubi4113r20Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule20_nondegenerate_complex : rule20_nondegenerate.Holds .complex :=
  rubi4113r20Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #15**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi4113r15Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule15_nondegenerate.conditions rule15_nondegenerate.body rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  intro env hc t hF
  have hcnd : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule15_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hW1 : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : env "e" ^ 2 * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg := hc (.gt (.int (-1)) (.var "m")) (by simp [rule15_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule15_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rule15_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e2, Toolkit.toInt_two]
    first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rule15_nondegenerate, Defined, eval, recEnv, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨fun h' => h (by omega), hW1'⟩
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule15_nondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule15_nondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u1 := (env "e" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "e" ^ 2 * (env "m" + 1))⁻¹ with hu2_def
    have hu1 : env "e" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hu2 : env "e" ^ 2 * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (rule15_nondegenerate.integrals.map (·.1)) Φ "x" w) rule15_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * u1 + (-1 * 2 * env "c") * u2 * Φ "I1" w := by
      funext w
      simp [rule15_nondegenerate, eval, recEnv, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hD0 : (env "d" + env "e" * t) ≠ 0 := ht (by omega)
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)) hlin).mul hSd).mul_const u1 |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inl hD0)
    have hZ2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) ^ 2 := by
      rw [zpow_add₀ hD0]; norm_cast
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ k = Y
    clear_value u1 u2
    simp only [h_m] at hu1 hu2 ⊢
    push_cast
    linear_combination (Y * (I.sin (env "a" + env "b" * t + env "c" * t ^ 2) + (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * env "e" * u2)) * hu1 + (-(Y * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * u1)) * hu2 + (-(Y * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * u2)) * hcnd

theorem rule15_nondegenerate_real : rule15_nondegenerate.Holds .real :=
  rubi4113r15Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule15_nondegenerate_complex : rule15_nondegenerate.Holds .complex :=
  rubi4113r15Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #16**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi4113r16Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule16_nondegenerate.conditions rule16_nondegenerate.body rule16_nondegenerate.result rule16_nondegenerate.integrals := by
  intro env hc t hF
  have hcnd : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule16_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hW1 : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule16_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : env "e" ^ 2 * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule16_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg := hc (.gt (.int (-1)) (.var "m")) (by simp [rule16_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule16_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rule16_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule16_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e2, Toolkit.toInt_two]
    first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rule16_nondegenerate, Defined, eval, recEnv, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨fun h' => h (by omega), hW1'⟩
  · simp only [rule16_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 2) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule16_nondegenerate.body = (env "d" + env "e" * t) ^ k * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule16_nondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u1 := (env "e" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "e" ^ 2 * (env "m" + 1))⁻¹ with hu2_def
    have hu1 : env "e" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hu2 : env "e" ^ 2 * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (rule16_nondegenerate.integrals.map (·.1)) Φ "x" w) rule16_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u1 + (2 * env "c") * u2 * Φ "I1" w := by
      funext w
      simp [rule16_nondegenerate, eval, recEnv, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hD0 : (env "d" + env "e" * t) ≠ 0 := ht (by omega)
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)) hlin).mul hCd).mul_const u1 |>.add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inl hD0)
    have hZ2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) ^ 2 := by
      rw [zpow_add₀ hD0]; norm_cast
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ k = Y
    clear_value u1 u2
    simp only [h_m] at hu1 hu2 ⊢
    push_cast
    linear_combination (Y * (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) - (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * env "e" * u2)) * hu1 + (Y * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * u1) * hu2 + (Y * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * u2) * hcnd

theorem rule16_nondegenerate_real : rule16_nondegenerate.Holds .real :=
  rubi4113r16Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule16_nondegenerate_complex : rule16_nondegenerate.Holds .complex :=
  rubi4113r16Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #21**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi4113r21Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule21_nondegenerate.conditions rule21_nondegenerate.body rule21_nondegenerate.result rule21_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule21_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : env "e" ^ 2 * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule21_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg := hc (.gt (.int (-1)) (.var "m")) (by simp [rule21_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule21_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule21_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rule21_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule21_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e2, Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e2, Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rule21_nondegenerate, Defined, eval, recEnv, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨fun h' => h (by omega), hW1'⟩
  · simp only [rule21_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k + 2) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule21_nondegenerate.body = (env "d" + env "e" * t) ^ k * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule21_nondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u1 := (env "e" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "e" ^ 2 * (env "m" + 1))⁻¹ with hu2_def
    have hu1 : env "e" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hu2 : env "e" ^ 2 * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (rule21_nondegenerate.integrals.map (·.1)) Φ "x" w) rule21_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * u1 + -1 * (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u2 * Φ "I1" w + -1 * 2 * env "c" * u2 * Φ "I2" w := by
      funext w
      simp [rule21_nondegenerate, eval, recEnv, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hD0 : (env "d" + env "e" * t) ≠ 0 := ht (by omega)
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)) hlin).mul hSd).mul_const u1 |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inl hD0)
    have hZ2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) ^ 2 := by
      rw [zpow_add₀ hD0]; norm_cast
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ k = Y
    clear_value u1 u2
    simp only [h_m] at hu1 hu2 ⊢
    push_cast
    linear_combination (Y * (I.sin (env "a" + env "b" * t + env "c" * t ^ 2) + (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * env "e" * u2)) * hu1 + (-(Y * (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * u1)) * hu2

theorem rule21_nondegenerate_real : rule21_nondegenerate.Holds .real :=
  rubi4113r21Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule21_nondegenerate_complex : rule21_nondegenerate.Holds .complex :=
  rubi4113r21Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.13 #22**: integration by parts, from `e (b + 2 c x) = (b e - 2 c d) + 2 c (d + e x)`. -/
theorem rubi4113r22Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule22_nondegenerate.conditions rule22_nondegenerate.body rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule22_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : env "e" ^ 2 * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule22_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg := hc (.gt (.int (-1)) (.var "m")) (by simp [rule22_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule22_nondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule22_nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) := by
    intro w h
    simp [rule22_nondegenerate, Defined, eval, hk_m, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule22_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e2, Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, e1, e2, Toolkit.toInt_two]
      first | done | exact fun h' => h (by omega) | exact fun h' => absurd h' (by omega) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
    simp [rule22_nondegenerate, Defined, eval, recEnv, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨fun h' => h (by omega), hW1'⟩
  · simp only [rule22_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ (k + 2) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, e1, e2, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule22_nondegenerate.body = (env "d" + env "e" * t) ^ k * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rule22_nondegenerate, eval, hk_m, Toolkit.toInt_two]
    set u1 := (env "e" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "e" ^ 2 * (env "m" + 1))⁻¹ with hu2_def
    have hu1 : env "e" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hu2 : env "e" ^ 2 * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (rule22_nondegenerate.integrals.map (·.1)) Φ "x" w) rule22_nondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * u1 + (env "b" * env "e" + -1 * 2 * env "c" * env "d") * u2 * Φ "I1" w + 2 * env "c" * u2 * Φ "I2" w := by
      funext w
      simp [rule22_nondegenerate, eval, recEnv, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; simp only [id]) | (funext w; ring1)
    have hSd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w + env "c" * w ^ 2)) (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hs _) hQ
    have hCd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w + env "c" * w ^ 2)) (-I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + env "c" * (2 * t))) t := HasDerivAt.comp t (hcs _) hQ
    have hD0 : (env "d" + env "e" * t) ≠ 0 := ht (by omega)
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)) hlin).mul hCd).mul_const u1 |>.add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inl hD0)
    have hZ2 : (env "d" + env "e" * t) ^ (k + 2) = (env "d" + env "e" * t) ^ k * (env "d" + env "e" * t) ^ 2 := by
      rw [zpow_add₀ hD0]; norm_cast
    rw [hZ1, hZ2]
    generalize (env "d" + env "e" * t) ^ k = Y
    clear_value u1 u2
    simp only [h_m] at hu1 hu2 ⊢
    push_cast
    linear_combination (Y * (I.cos (env "a" + env "b" * t + env "c" * t ^ 2) - (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * env "e" * u2)) * hu1 + (Y * (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) * (env "b" + 2 * env "c" * t) * u1) * hu2

theorem rule22_nondegenerate_real : rule22_nondegenerate.Holds .real :=
  rubi4113r22Nondeg_holds Interp.real Interp.real_lt_rat Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule22_nondegenerate_complex : rule22_nondegenerate.Holds .complex :=
  rubi4113r22Nondeg_holds Interp.complex Interp.complex_lt_rat Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec94_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec94_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- ∫ (d + e x) sin(a + b x + c x^2), when 2 c ≠ 0 -/
def rule17_linearSinTrinomialNondegenerate : CRule where
  id := "integration.linear_sin_trinomial_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9121
  description := "∫ (d + e x) sin(a + b x + c x^2), when 2 c ≠ 0"
  provenance := Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:17" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#17"

/-- ∫ (d + e x) cos(a + b x + c x^2), when 2 c ≠ 0 -/
def rule18_linearCosTrinomialNondegenerate : CRule where
  id := "integration.linear_cos_trinomial_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9122
  description := "∫ (d + e x) cos(a + b x + c x^2), when 2 c ≠ 0"
  provenance := Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:18" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#18"

/-- Complete the square in sin(a + b x + c x^2), when 4 c ≠ 0 -/
def rule3_sinTrinomialSquareNondegenerate : CRule where
  id := "integration.sin_trinomial_square_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))) (.var "I2")))
  integrals := [("I1", .app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))), ("I2", .app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9123
  description := "Complete the square in sin(a + b x + c x^2), when 4 c ≠ 0"
  provenance := Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:3" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#3"

/-- Complete the square in cos(a + b x + c x^2), when 4 c ≠ 0 -/
def rule4_cosTrinomialSquareNondegenerate : CRule where
  id := "integration.cos_trinomial_square_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I1")) (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I2")))
  integrals := [("I1", .app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))), ("I2", .app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9124
  description := "Complete the square in cos(a + b x + c x^2), when 4 c ≠ 0"
  provenance := Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:4" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem linSinQuadNondeg_holds (I : Interp 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule17_linearSinTrinomialNondegenerate.conditions rule17_linearSinTrinomialNondegenerate.body rule17_linearSinTrinomialNondegenerate.result rule17_linearSinTrinomialNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule17_linearSinTrinomialNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rule17_linearSinTrinomialNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17_linearSinTrinomialNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule17_linearSinTrinomialNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule17_linearSinTrinomialNondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rule17_linearSinTrinomialNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rule17_linearSinTrinomialNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (((hasDerivAt_id' t).const_mul _).const_add _).add ((hasDerivAt_pow 2 t).const_mul _)
    have hT := HasDerivAt.comp t (hcs _) hQd
    have hfun : (fun w => eval I (recEnv env (rule17_linearSinTrinomialNondegenerate.integrals.map (·.1)) Φ "x" w) rule17_linearSinTrinomialNondegenerate.result) =
        fun w => (((((-1) * env "e") * I.cos ((env "a" + (env "b" * w)) + (env "c" * w ^ 2))) * (2 * env "c")⁻¹) + (((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")) * (2 * env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rule17_linearSinTrinomialNondegenerate, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hT.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rule17_linearSinTrinomialNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring) | (trace_state; sorry)

theorem linCosQuadNondeg_holds (I : Interp 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivRecHolds I "x" rule18_linearCosTrinomialNondegenerate.conditions rule18_linearCosTrinomialNondegenerate.body rule18_linearCosTrinomialNondegenerate.result rule18_linearCosTrinomialNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rule18_linearCosTrinomialNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rule18_linearCosTrinomialNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule18_linearCosTrinomialNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule18_linearCosTrinomialNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule18_linearCosTrinomialNondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rule18_linearCosTrinomialNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rule18_linearCosTrinomialNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (((hasDerivAt_id' t).const_mul _).const_add _).add ((hasDerivAt_pow 2 t).const_mul _)
    have hT := HasDerivAt.comp t (hs _) hQd
    have hfun : (fun w => eval I (recEnv env (rule18_linearCosTrinomialNondegenerate.integrals.map (·.1)) Φ "x" w) rule18_linearCosTrinomialNondegenerate.result) =
        fun w => (((env "e" * I.sin ((env "a" + (env "b" * w)) + (env "c" * w ^ 2))) * (2 * env "c")⁻¹) + (((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")) * (2 * env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rule18_linearCosTrinomialNondegenerate, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hT.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rule18_linearCosTrinomialNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring) | (trace_state; sorry)

theorem sinTrinomSqNondeg_holds (I : Interp 𝕜) [CharZero 𝕜]
    (hsub : ∀ u v : 𝕜, I.sin (u - v) = I.sin u * I.cos v - I.cos u * I.sin v)
    (hcsub : ∀ u v : 𝕜, I.cos (u - v) = I.cos u * I.cos v + I.sin u * I.sin v) :
    AntiderivRecHolds I "x" rule3_sinTrinomialSquareNondegenerate.conditions rule3_sinTrinomialSquareNondegenerate.body rule3_sinTrinomialSquareNondegenerate.result rule3_sinTrinomialSquareNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule3_sinTrinomialSquareNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rule3_sinTrinomialSquareNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_sinTrinomialSquareNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rule3_sinTrinomialSquareNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;> first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule3_sinTrinomialSquareNondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rule3_sinTrinomialSquareNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rule3_sinTrinomialSquareNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (rule3_sinTrinomialSquareNondegenerate.integrals.map (·.1)) Φ "x" w) rule3_sinTrinomialSquareNondegenerate.result) =
        fun w => ((I.cos ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I1" w) + (((-1) * I.sin ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹)) * Φ "I2" w)) := by
      funext w
      simp [rule3_sinTrinomialSquareNondegenerate, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have e1 : eval I (Function.update env "x" t) (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.sin ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e2 : eval I (Function.update env "x" t) (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.cos ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e3 : eval I (Function.update env "x" t) rule3_sinTrinomialSquareNondegenerate.body = I.sin ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) := by simp [rule3_sinTrinomialSquareNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hq : ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) = ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) - ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) := by field_simp; ring
    first | (rw [e1, e2, e3, hq, hsub]; ring) | (trace_state; sorry)

theorem cosTrinomSqNondeg_holds (I : Interp 𝕜) [CharZero 𝕜]
    (hsub : ∀ u v : 𝕜, I.sin (u - v) = I.sin u * I.cos v - I.cos u * I.sin v)
    (hcsub : ∀ u v : 𝕜, I.cos (u - v) = I.cos u * I.cos v + I.sin u * I.sin v) :
    AntiderivRecHolds I "x" rule4_cosTrinomialSquareNondegenerate.conditions rule4_cosTrinomialSquareNondegenerate.body rule4_cosTrinomialSquareNondegenerate.result rule4_cosTrinomialSquareNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule4_cosTrinomialSquareNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rule4_cosTrinomialSquareNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4_cosTrinomialSquareNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rule4_cosTrinomialSquareNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;> first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule4_cosTrinomialSquareNondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rule4_cosTrinomialSquareNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rule4_cosTrinomialSquareNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (rule4_cosTrinomialSquareNondegenerate.integrals.map (·.1)) Φ "x" w) rule4_cosTrinomialSquareNondegenerate.result) =
        fun w => ((I.cos ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I1" w) + (I.sin ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule4_cosTrinomialSquareNondegenerate, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have e1 : eval I (Function.update env "x" t) (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.cos ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e2 : eval I (Function.update env "x" t) (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.sin ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e3 : eval I (Function.update env "x" t) rule4_cosTrinomialSquareNondegenerate.body = I.cos ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) := by simp [rule4_cosTrinomialSquareNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hq : ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) = ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) - ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) := by field_simp; ring
    first | (rw [e1, e2, e3, hq, hcsub]; ring) | (trace_state; sorry)

theorem rule17_linearSinTrinomialNondegenerate_real : rule17_linearSinTrinomialNondegenerate.Holds .real := linSinQuadNondeg_holds Interp.real Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule17_linearSinTrinomialNondegenerate_complex : rule17_linearSinTrinomialNondegenerate.Holds .complex := linSinQuadNondeg_holds Interp.complex Complex.hasDerivAt_sin Complex.hasDerivAt_cos

theorem rule18_linearCosTrinomialNondegenerate_real : rule18_linearCosTrinomialNondegenerate.Holds .real := linCosQuadNondeg_holds Interp.real Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rule18_linearCosTrinomialNondegenerate_complex : rule18_linearCosTrinomialNondegenerate.Holds .complex := linCosQuadNondeg_holds Interp.complex Complex.hasDerivAt_sin Complex.hasDerivAt_cos

theorem rule3_sinTrinomialSquareNondegenerate_real : rule3_sinTrinomialSquareNondegenerate.Holds .real := sinTrinomSqNondeg_holds Interp.real Real.sin_sub Real.cos_sub

theorem rule3_sinTrinomialSquareNondegenerate_complex : rule3_sinTrinomialSquareNondegenerate.Holds .complex := sinTrinomSqNondeg_holds Interp.complex Complex.sin_sub Complex.cos_sub

theorem rule4_cosTrinomialSquareNondegenerate_real : rule4_cosTrinomialSquareNondegenerate.Holds .real := cosTrinomSqNondeg_holds Interp.real Real.sin_sub Real.cos_sub

theorem rule4_cosTrinomialSquareNondegenerate_complex : rule4_cosTrinomialSquareNondegenerate.Holds .complex := cosTrinomSqNondeg_holds Interp.complex Complex.sin_sub Complex.cos_sub

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.13 #25: rewriting as the same integral. -/
theorem rubi4113r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions
      rule25.body rule25.result
      rule25.integrals := by
  intro env _ t hF
  simp [rule25, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule25_fractional_real : rule25.HoldsF .real :=
  rubi4113r25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule25_fractional_complex : rule25.HoldsF .complex :=
  rubi4113r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.13 #13: lowering `m` by 2. -/
theorem rubi4113r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
  rubi4113r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex :=
  rubi4113r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.13 #14: lowering `m` by 2. -/
theorem rubi4113r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions
      rule14_nondegenerate.body rule14_nondegenerate.result
      rule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
  rubi4113r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
  rubi4113r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.13 #19: splitting into two integrals. -/
theorem rubi4113r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body rule19_nondegenerate.result
      rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  rubi4113r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex :=
  rubi4113r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.13 #20: splitting into two integrals. -/
theorem rubi4113r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body rule20_nondegenerate.result
      rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rubi4113r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rubi4113r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.13 #15: raising `m` by 2. -/
theorem rubi4113r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body rule15_nondegenerate.result
      rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
  rubi4113r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex :=
  rubi4113r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.13 #16: raising `m` by 2. -/
theorem rubi4113r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions
      rule16_nondegenerate.body rule16_nondegenerate.result
      rule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hl1, ⟨hn1, hn2⟩, hn3, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real :=
  rubi4113r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF .complex :=
  rubi4113r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.1.13 #21: splitting into two integrals. -/
theorem rubi4113r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions
      rule21_nondegenerate.body rule21_nondegenerate.result
      rule21_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule21_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.sin _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF .real :=
  rubi4113r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF .complex :=
  rubi4113r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.1.13 #22: splitting into two integrals. -/
theorem rubi4113r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions
      rule22_nondegenerate.body rule22_nondegenerate.result
      rule22_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule22_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (chain (f := fun v => a + b * v + c * v ^ 2) (fc.cos _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_shift hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.sq (a + b * t + c * t ^ 2)
  generalize I.sin (a + b * t + c * t ^ 2) = sn1 at *
  generalize I.cos (a + b * t + c * t ^ 2) = cs1 at *
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 2) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
  rubi4113r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex :=
  rubi4113r22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule7_fractional_real : rule7.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule8_fractional_real : rule8.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule9_fractional_real : rule9.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule10_fractional_real : rule10.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S4_1_13

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare_complex : OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule4_cosTrinomialSquareNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare, OSR.Rubi.S4_1_13.rule4_cosTrinomialSquareNondegenerate, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule4_cosTrinomialSquareNondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare_real : OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule4_cosTrinomialSquareNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare, OSR.Rubi.S4_1_13.rule4_cosTrinomialSquareNondegenerate, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule4_cosTrinomialSquare, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule4_cosTrinomialSquareNondegenerate_real

theorem OSR.Rubi.S4_1_13.rule18_linearCosTrinomial_complex : OSR.Rubi.S4_1_13.rule18_linearCosTrinomial.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule18_linearCosTrinomialNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule18_linearCosTrinomial, OSR.Rubi.S4_1_13.rule18_linearCosTrinomialNondegenerate, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule18_linearCosTrinomial, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule18_linearCosTrinomial, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule18_linearCosTrinomialNondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule18_linearCosTrinomial_real : OSR.Rubi.S4_1_13.rule18_linearCosTrinomial.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule18_linearCosTrinomialNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule18_linearCosTrinomial, OSR.Rubi.S4_1_13.rule18_linearCosTrinomialNondegenerate, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule18_linearCosTrinomial, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule18_linearCosTrinomial, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule18_linearCosTrinomialNondegenerate_real

theorem OSR.Rubi.S4_1_13.rule17_linearSinTrinomial_complex : OSR.Rubi.S4_1_13.rule17_linearSinTrinomial.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule17_linearSinTrinomialNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule17_linearSinTrinomial, OSR.Rubi.S4_1_13.rule17_linearSinTrinomialNondegenerate, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule17_linearSinTrinomial, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule17_linearSinTrinomial, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule17_linearSinTrinomialNondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule17_linearSinTrinomial_real : OSR.Rubi.S4_1_13.rule17_linearSinTrinomial.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule17_linearSinTrinomialNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule17_linearSinTrinomial, OSR.Rubi.S4_1_13.rule17_linearSinTrinomialNondegenerate, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule17_linearSinTrinomial, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule17_linearSinTrinomial, OSR.Toolkit.Statements.Helpers.detCD, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule17_linearSinTrinomialNondegenerate_real

theorem OSR.Rubi.S4_1_13.rule1_complex : OSR.Rubi.S4_1_13.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule1, OSR.Rubi.S4_1_13.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule1])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule1_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule1_real : OSR.Rubi.S4_1_13.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule1_nondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule1, OSR.Rubi.S4_1_13.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule1])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule1_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule11_complex : OSR.Rubi.S4_1_13.rule11.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule11_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule11, OSR.Rubi.S4_1_13.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule11])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule11])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule11_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule11_real : OSR.Rubi.S4_1_13.rule11.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule11_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule11, OSR.Rubi.S4_1_13.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule11])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule11])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule11_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule12_complex : OSR.Rubi.S4_1_13.rule12.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule12, OSR.Rubi.S4_1_13.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule12])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule12])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule12_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule12_real : OSR.Rubi.S4_1_13.rule12.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule12, OSR.Rubi.S4_1_13.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule12])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule12])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule12_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule13_complex : OSR.Rubi.S4_1_13.rule13.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule13, OSR.Rubi.S4_1_13.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule13])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule13])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule13_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule13_fractional_complex : OSR.Rubi.S4_1_13.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_13.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule13, OSR.Rubi.S4_1_13.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule13])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule13])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_13.rule13_fractional_real : OSR.Rubi.S4_1_13.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_13.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule13, OSR.Rubi.S4_1_13.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule13])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule13])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule13_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_13.rule13_real : OSR.Rubi.S4_1_13.rule13.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule13, OSR.Rubi.S4_1_13.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule13])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule13])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule13_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule14_listRule14_complex : OSR.Rubi.S4_1_13.rule14_listRule14.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule14_listRule14, OSR.Rubi.S4_1_13.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule14_listRule14])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule14_listRule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule14_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule14_listRule14_fractional_complex : OSR.Rubi.S4_1_13.rule14_listRule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_13.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule14_listRule14, OSR.Rubi.S4_1_13.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule14_listRule14])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule14_listRule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule14_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_13.rule14_listRule14_fractional_real : OSR.Rubi.S4_1_13.rule14_listRule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_13.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule14_listRule14, OSR.Rubi.S4_1_13.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule14_listRule14])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule14_listRule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule14_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_13.rule14_listRule14_real : OSR.Rubi.S4_1_13.rule14_listRule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule14_listRule14, OSR.Rubi.S4_1_13.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule14_listRule14])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule14_listRule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule14_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule15_listRule15_complex : OSR.Rubi.S4_1_13.rule15_listRule15.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule15_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule15_listRule15, OSR.Rubi.S4_1_13.rule15_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule15_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule15_listRule15_fractional_complex : OSR.Rubi.S4_1_13.rule15_listRule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_13.rule15_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule15_listRule15, OSR.Rubi.S4_1_13.rule15_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule15_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_13.rule15_listRule15_fractional_real : OSR.Rubi.S4_1_13.rule15_listRule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_13.rule15_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule15_listRule15, OSR.Rubi.S4_1_13.rule15_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule15_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_13.rule15_listRule15_real : OSR.Rubi.S4_1_13.rule15_listRule15.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule15_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule15_listRule15, OSR.Rubi.S4_1_13.rule15_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule15_listRule15])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule15_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule16_complex : OSR.Rubi.S4_1_13.rule16.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule16_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule16, OSR.Rubi.S4_1_13.rule16_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule16])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule16])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule16])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule16_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule16_fractional_complex : OSR.Rubi.S4_1_13.rule16.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_13.rule16_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule16, OSR.Rubi.S4_1_13.rule16_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule16])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule16])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule16_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_13.rule16_fractional_real : OSR.Rubi.S4_1_13.rule16.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_13.rule16_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule16, OSR.Rubi.S4_1_13.rule16_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule16])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule16])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule16_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_13.rule16_real : OSR.Rubi.S4_1_13.rule16.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule16_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule16, OSR.Rubi.S4_1_13.rule16_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule16])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule16])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule16])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule16_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule19_listRule19_complex : OSR.Rubi.S4_1_13.rule19_listRule19.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule19_listRule19, OSR.Rubi.S4_1_13.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule19_listRule19])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule19_listRule19])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule19_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule19_listRule19_fractional_complex : OSR.Rubi.S4_1_13.rule19_listRule19.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_13.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule19_listRule19, OSR.Rubi.S4_1_13.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule19_listRule19])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule19_listRule19])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule19_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_13.rule19_listRule19_fractional_real : OSR.Rubi.S4_1_13.rule19_listRule19.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_13.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule19_listRule19, OSR.Rubi.S4_1_13.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule19_listRule19])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule19_listRule19])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule19_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_13.rule19_listRule19_real : OSR.Rubi.S4_1_13.rule19_listRule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule19_listRule19, OSR.Rubi.S4_1_13.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule19_listRule19])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule19_listRule19])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule19_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule2_complex : OSR.Rubi.S4_1_13.rule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule2, OSR.Rubi.S4_1_13.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule2])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule2_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule2_real : OSR.Rubi.S4_1_13.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule2_nondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule2, OSR.Rubi.S4_1_13.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule2])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule2_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule20_listRule20_complex : OSR.Rubi.S4_1_13.rule20_listRule20.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule20_listRule20, OSR.Rubi.S4_1_13.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule20_listRule20])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule20_listRule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule20_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule20_listRule20_fractional_complex : OSR.Rubi.S4_1_13.rule20_listRule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_13.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule20_listRule20, OSR.Rubi.S4_1_13.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule20_listRule20])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule20_listRule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_13.rule20_listRule20_fractional_real : OSR.Rubi.S4_1_13.rule20_listRule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_13.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule20_listRule20, OSR.Rubi.S4_1_13.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule20_listRule20])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule20_listRule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_13.rule20_listRule20_real : OSR.Rubi.S4_1_13.rule20_listRule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule20_listRule20, OSR.Rubi.S4_1_13.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule20_listRule20])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule20_listRule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule20_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule21_listRule21_complex : OSR.Rubi.S4_1_13.rule21_listRule21.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule21_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule21_listRule21, OSR.Rubi.S4_1_13.rule21_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule21_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule21_listRule21_fractional_complex : OSR.Rubi.S4_1_13.rule21_listRule21.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_13.rule21_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule21_listRule21, OSR.Rubi.S4_1_13.rule21_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_13.rule21_listRule21_fractional_real : OSR.Rubi.S4_1_13.rule21_listRule21.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_13.rule21_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule21_listRule21, OSR.Rubi.S4_1_13.rule21_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule21_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_13.rule21_listRule21_real : OSR.Rubi.S4_1_13.rule21_listRule21.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule21_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule21_listRule21, OSR.Rubi.S4_1_13.rule21_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule21_listRule21])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule21_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule22_complex : OSR.Rubi.S4_1_13.rule22.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule22, OSR.Rubi.S4_1_13.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule22])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule22])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule22])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule22_nondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule22_fractional_complex : OSR.Rubi.S4_1_13.rule22.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_13.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule22, OSR.Rubi.S4_1_13.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule22])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule22])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule22])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule22_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_13.rule22_fractional_real : OSR.Rubi.S4_1_13.rule22.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_13.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule22, OSR.Rubi.S4_1_13.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule22])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule22])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule22])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule22_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_13.rule22_real : OSR.Rubi.S4_1_13.rule22.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule22, OSR.Rubi.S4_1_13.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule22])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_13.rule22])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule22])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule22_nondegenerate_real

theorem OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare_complex : OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_13.rule3_sinTrinomialSquareNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare, OSR.Rubi.S4_1_13.rule3_sinTrinomialSquareNondegenerate, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_13.rule3_sinTrinomialSquareNondegenerate_complex

theorem OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare_real : OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_13.rule3_sinTrinomialSquareNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare, OSR.Rubi.S4_1_13.rule3_sinTrinomialSquareNondegenerate, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S4_1_13.rule3_sinTrinomialSquare, OSR.Toolkit.Statements.Helpers.discr, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_sq, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_mul])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_13.rule3_sinTrinomialSquareNondegenerate_real
