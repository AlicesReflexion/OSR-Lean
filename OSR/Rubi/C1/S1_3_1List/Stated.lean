module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1List: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_1List

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.1 #1 -/
def listRule1 : CRule where
  id := "integration.rubi_1_3_1_r1"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 3) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 3))) (.pow (.var "b") (.int (-1))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 3) (.var "d")) (.int (-1)))) (.var "x")))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19009
  description := "RUBI 1.3.1 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:1" "1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p.m#1"

end

end OSR.Rubi.S1_3_1List
