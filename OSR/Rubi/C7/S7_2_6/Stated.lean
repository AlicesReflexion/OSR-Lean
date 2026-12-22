module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def rule2_constant : CRule where
  id := "integration.rubi_7_2_6_r2_constant"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:2"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul Toolkit.Statements.linear (Toolkit.Statements.outer .arccosh "n" (Toolkit.Statements.linearParts_affine "c" "d"))
  result := .app2 .mul (Toolkit.Statements.outer .arccosh "n" (.var "c")) (.var "I1")
  integrals := [("I1", Toolkit.Statements.linear)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.var "d") (.int 0)]
  priority := 19707
  description := "RUBI 7.2.6 #2: remove a constant arccosh factor"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:2"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#2"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.2.6 #16 -/
def rule16 : CRule where
  id := "integration.rubi_7_2_6_r16"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:16"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.var "n") (.int 1))) (.var "x")) (.app2 .root (.app2 .add (.app2 .add (.int (-1)) (.var "c")) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.int 2))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 9930
  description := "RUBI 7.2.6 #16"
  provenance := Toolkit.Statements.Helpers.integrationRec124_migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:16" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := []

/-- RUBI 7.2.6 #7 -/
def rule7 : CRule where
  id := "integration.rubi_7_2_6_r7"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "n")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 4))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app2 .root (.app2 .add (.app2 .add (.int (-1)) (.var "c")) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.var "n")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 9931
  description := "RUBI 7.2.6 #7"
  provenance := Toolkit.Statements.Helpers.integrationRec124_migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:7" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.2.6 #1 -/
def rule1 : CRule where
  id := "integration.rubi_7_2_6_r1"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19063
  description := "RUBI 7.2.6 #1"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:1" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#1"

/-- RUBI 7.2.6 #19 -/
def rule19 : CRule where
  id := "integration.rubi_7_2_6_r19"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .arccosh (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.var "n")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int 2))) (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arccosh (.var "x")) (.var "n")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.var "x")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))]
  independent := ["b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19064
  description := "RUBI 7.2.6 #19"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:19" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#19"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.2.6 #17 -/
def rule17 : CRule where
  id := "integration.rubi_7_2_6_r17"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .arccosh (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.var "n")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .tanh (.var "x"))))]
  substs := [("I1", (.app1 .arccosh (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))))]
  independent := ["a", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19321
  description := "RUBI 7.2.6 #17"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:17" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#17"

/-- RUBI 7.2.6 #4 -/
def rule4 : CRule where
  id := "integration.rubi_7_2_6_r4"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "B") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "c")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19388
  description := "RUBI 7.2.6 #4"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:4" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.2.6 #3 -/
def rule3 : CRule where
  id := "integration.rubi_7_2_6_r3"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "A", "B", "C", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "B") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "c")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19641
  description := "RUBI 7.2.6 #3"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:3" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#3"

/-- RUBI 7.2.6 #2 -/
def rule2 : CRule where
  id := "integration.rubi_7_2_6_r2"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19707
  description := "RUBI 7.2.6 #2"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:2" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#2"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.2.6 #18 -/
def rule18 : CRule where
  id := "integration.rubi_7_2_6_r18"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app1 .arccosh (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arccosh (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m"))))]
  independent := ["u", "c", "a", "b", "n", "m"]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 207255
  description := "RUBI 7.2.6 #18"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:18" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#18"

/-- RUBI 7.2.6 #20 -/
def rule20 : CRule where
  id := "integration.rubi_7_2_6_r20"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:20"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.app1 .arccosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app1 .sinh (.var "x"))))]
  substs := [("I1", (.app1 .arccosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["f", "c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 1)]
  priority := 207257
  description := "RUBI 7.2.6 #20"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:20" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#20"

/-- RUBI 7.2.6 #21 -/
def rule21 : CRule where
  id := "integration.rubi_7_2_6_r21"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.app1 .arccosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .cosh (.var "x")) (.pow (.var "b") (.int (-1))))) (.var "m")) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app1 .sinh (.var "x"))))]
  substs := [("I1", (.app1 .arccosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["m", "f", "c", "a", "b", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 1)]
  priority := 207258
  description := "RUBI 7.2.6 #21"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:21" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#21"

end

end OSR.Rubi.S7_2_6
