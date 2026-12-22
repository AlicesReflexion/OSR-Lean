module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_1

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule2 : CRule where
  id := "integration.rubi_1_3_1_r4"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 3600
  description := "RUBI 1.3.1 #4"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:4" "1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p.m#4"

def rule12 : CRule where
  id := "integration.rubi_1_3_2_r1"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.var "a") (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 3610
  description := "RUBI 1.3.2 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:1" "1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p.m#1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.1 #5 -/
def rule3 : CRule where
  id := "integration.rubi_1_3_1_r5"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203059
  description := "RUBI 1.3.1 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:5" "1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p.m#5"

/-- RUBI 1.3.1 #4 -/
def rule4_u : CRule where
  id := "integration.rubi_1_3_1_u_r4"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 3) (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "d", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203060
  description := "RUBI 1.3.1 #4"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:4" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#4"

/-- RUBI 1.3.1 #5 -/
def rule5_u : CRule where
  id := "integration.rubi_1_3_1_u_r5"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 3) (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 3) (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "d", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203061
  description := "RUBI 1.3.1 #5"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:5" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#5"

/-- RUBI 1.3.2 #2 -/
def rule13 : CRule where
  id := "integration.rubi_1_3_2_r2"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["e", "f", "m", "a", "b", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203069
  description := "RUBI 1.3.2 #2"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:2" "1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p.m#2"

/-- RUBI 1.3.2 #3 -/
def rule14 : CRule where
  id := "integration.rubi_1_3_2_r3"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "d", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 203070
  description := "RUBI 1.3.2 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:3" "1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p.m#3"

/-- RUBI 1.3.1 #15 -/
def rule15 : CRule where
  id := "integration.rubi_1_3_1_r15"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 3) (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "d", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203071
  description := "RUBI 1.3.1 #15"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:15" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#15"

/-- RUBI 1.3.1 #16 -/
def rule16 : CRule where
  id := "integration.rubi_1_3_1_r16"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 3) (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.pow (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.int 3) (.pow (.int 12) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "b")) (.var "d")) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d")) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.int 18) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["e", "f", "m", "a", "b", "d", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .nint (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203072
  description := "RUBI 1.3.1 #16"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:16" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#16"

/-- RUBI 1.3.1 #17 -/
def rule17 : CRule where
  id := "integration.rubi_1_3_1_r17"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.int 3) (.var "d")) (.int (-1)))) (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1))))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "x") (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 3) (.var "d")) (.int (-1))))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203073
  description := "RUBI 1.3.1 #17"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:17" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#17"

/-- RUBI 1.3.1 #18 -/
def rule18 : CRule where
  id := "integration.rubi_1_3_1_r18"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.app2 .mul (.int 3) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "c") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.var "b") (.int 3))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 18) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 27)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203074
  description := "RUBI 1.3.1 #18"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:18" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#18"

/-- RUBI 1.3.1 #19 -/
def rule19 : CRule where
  id := "integration.rubi_1_3_1_r19"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "c") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.var "b") (.int 3))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 18) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 27)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203075
  description := "RUBI 1.3.1 #19"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:19" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#19"

end

end OSR.Rubi.S1_3_1
