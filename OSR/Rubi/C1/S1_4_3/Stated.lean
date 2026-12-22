module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule4 : CRule where
  id := "integration.release4173_1_4_3_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "p")))) (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.var "n")))), ("I2", (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (2)))))]
  conditions := [.eq (.var "p") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)),
    .ne (.var "u") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p", "u"]
  priority := 2591
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule63 : CRule where
  id := "integration.release4173_1_4_3_r63"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:63"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int (2))))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n")))) (.int (-1))))), ("I2", (.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .add (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int (2))))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (2)))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)),
    .ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "u"]
  excluded := [(.app2 .add (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))]
  priority := 2647
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#63", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rule63` uses, with their registered meanings. -/
noncomputable def rule63.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.3 #22 -/
def rule29 : CRule where
  id := "integration.rubi_1_3_3_r22"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:22"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int 2))) (.var "d")) (.pow (.var "x") (.int 3))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2)) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9514
  description := "RUBI 1.3.3 #22"
  provenance := Toolkit.Statements.Helpers.integrationRec120_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:22" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#22"

/-- RUBI 1.3.3 #35 -/
def rule48 : CRule where
  id := "integration.rubi_1_3_3_r35"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.pow (.var "d") (.int 3)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9515
  description := "RUBI 1.3.3 #35"
  provenance := Toolkit.Statements.Helpers.integrationRec120_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:35" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#35"

/-- RUBI 1.3.3 #5 -/
def rule5 : CRule where
  id := "integration.rubi_1_3_3_r5"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "p")))) (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "I1")) (.app2 .mul (.var "c") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.eq (.var "p") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]
  priority := 9516
  description := "RUBI 1.3.3 #5"
  provenance := Toolkit.Statements.Helpers.integrationRec120_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:5" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := []

/-- RUBI 1.3.3 #7 -/
def rule12 : CRule where
  id := "integration.rubi_1_3_3_r7"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 5) (.var "b")) (.var "c")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "b") (.int 2))) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "a")) (.var "c")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "h") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 10) (.var "c")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.var "c") (.int 2))) (.var "f")) (.var "g")) (.var "h")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "c") (.int 2))) (.var "f")) (.pow (.var "h") (.int 2))) (.pow (.var "x") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h")))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 5) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "h")) (.var "x")))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 15) (.pow (.var "c") (.int 2))) (.var "f")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.int (-1)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2)))
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "e") (.int 2))) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h"))))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9517
  description := "RUBI 1.3.3 #7"
  provenance := Toolkit.Statements.Helpers.integrationRec120_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:7" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.3 #6 -/
def rule11 : CRule where
  id := "integration.rubi_1_3_3_r6"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))]
  priority := 11899
  description := "RUBI 1.3.3 #6"
  provenance := Toolkit.Statements.Helpers.integrationRec162_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:6" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#6"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.3 #24 -/
def rule31 : CRule where
  id := "integration.rubi_1_3_3_r24"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))))) (.int 2)) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2)) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.var "a")) (.int 0)]
  priority := 11910
  description := "RUBI 1.3.3 #24"
  provenance := Toolkit.Statements.Helpers.integrationRec163_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:24" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#24"

/-- RUBI 1.3.3 #36 -/
def rule49 : CRule where
  id := "integration.rubi_1_3_3_r36"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.pow (.var "d") (.int 3)) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3))))) (.pow (.pow (.var "d") (.int 3)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I3", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11912
  description := "RUBI 1.3.3 #36"
  provenance := Toolkit.Statements.Helpers.integrationRec163_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:36" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#36"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.3 #28 -/
def rule35 : CRule where
  id := "integration.rubi_1_3_3_r28"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-6)) (.var "a")) (.pow (.var "d") (.int 3))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 22)) (.var "a")) (.pow (.var "d") (.int 3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.pow (.var "d") (.int 4))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12154
  description := "RUBI 1.3.3 #28"
  provenance := Toolkit.Statements.Helpers.integrationRec170_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:28" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#28"

/-- RUBI 1.3.3 #27 -/
def rule34 : CRule where
  id := "integration.rubi_1_3_3_r27"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12176
  description := "RUBI 1.3.3 #27"
  provenance := Toolkit.Statements.Helpers.integrationRec170_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:27" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#27"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.3 #31 -/
def rule39 : CRule where
  id := "integration.rubi_1_3_3_r31"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .or (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0)) (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0)),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 18333
  description := "RUBI 1.3.3 #31"
  provenance := Toolkit.Statements.Helpers.integrationRec192_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:31" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#31"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.3 #9 -/
def rule16 : CRule where
  id := "integration.rubi_1_3_3_r9"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int 2))))) (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.var "e")) (.app2 .mul (.var "b") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "n", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19006
  description := "RUBI 1.3.3 #9"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:9" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#9"

/-- RUBI 1.3.3 #15 -/
def rule22 : CRule where
  id := "integration.rubi_1_3_3_r15"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.var "e")) (.pow (.var "f") (.app2 .mul (.int 2) (.var "m")))) (.int (-1)))) (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))) (.pow (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "c", "d", "e", "f", "g", "i", "n", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)),
    .ne (.var "g") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19007
  description := "RUBI 1.3.3 #15"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:15" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#15"

/-- RUBI 1.3.3 #14 -/
def rule21 : CRule where
  id := "integration.rubi_1_3_3_r14"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.pow (.var "f") (.app2 .mul (.int 2) (.var "m"))) (.int (-1)))) (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int 2))))) (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))) (.pow (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.var "e")) (.app2 .mul (.var "b") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "n", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)),
    .ne (.var "h") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19071
  description := "RUBI 1.3.3 #14"
  provenance := Toolkit.Statements.Helpers.integrationRec194_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:14" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.3 #13 -/
def rule20 : CRule where
  id := "integration.rubi_1_3_3_r13"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:13"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m"))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1))) (.pow (.var "e") (.app2 .add (.var "p") (.int 1)))) (.pow (.var "f") (.app2 .mul (.int 2) (.var "m")))) (.int (-1)))) (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "m"))) (.app2 .mul (.int (-1)) (.var "p"))) (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "f") (.int 2))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "f") (.int 2))) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "c", "e", "f", "g", "i", "n", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .int (.var "p"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)),
    .ne (.var "p") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19327
  description := "RUBI 1.3.3 #13"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:13" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#13"

/-- RUBI 1.3.3 #25 -/
def rule32 : CRule where
  id := "integration.rubi_1_3_3_r25"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.var "d") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 19328
  description := "RUBI 1.3.3 #25"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:25" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#25"

/-- RUBI 1.3.3 #12 -/
def rule19 : CRule where
  id := "integration.rubi_1_3_3_r12"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:12"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 2) (.app2 .add (.var "m") (.int 1))) (.pow (.var "e") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))) (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.pow (.var "f") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "f") (.int 2))) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "c", "e", "f", "g", "h", "n", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19392
  description := "RUBI 1.3.3 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:12" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#12"

/-- RUBI 1.3.3 #23 -/
def rule30 : CRule where
  id := "integration.rubi_1_3_3_r23"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2)) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "a")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19393
  description := "RUBI 1.3.3 #23"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:23" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#23"

/-- RUBI 1.3.3 #34 -/
def rule47 : CRule where
  id := "integration.rubi_1_3_3_r34"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "x")) (.pow (.var "g") (.int (-1))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "e", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "g") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.var "a")) (.pow (.var "h") (.int 3)))) (.int 0),
    .eq (.app2 .add (.pow (.var "g") (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "h"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 19394
  description := "RUBI 1.3.3 #34"
  provenance := Toolkit.Statements.Helpers.integrationRec195_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:34" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#34"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.3.3 #10 -/
def rule17 : CRule where
  id := "integration.rubi_1_3_3_r10"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.app2 .add (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "c", "d", "e", "f", "g", "h", "n", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "h") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19648
  description := "RUBI 1.3.3 #10"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:10" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#10"

/-- RUBI 1.3.3 #21 -/
def rule28 : CRule where
  id := "integration.rubi_1_3_3_r21"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.eq (.var "p") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19649
  description := "RUBI 1.3.3 #21"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:21" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#21"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #1 -/
def rule1 : CRule where
  id := "integration.rubi_1_3_3_r1"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.var "x") (.int (-1)))))]
  independent := ["u", "e", "a", "b", "f", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 203231
  description := "RUBI 1.3.3 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:1" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := []

/-- RUBI 1.3.3 #2 -/
def rule2 : CRule where
  id := "integration.rubi_1_3_3_r2"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))),
    ("I2", (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))]
  independent := ["u", "e", "a", "b", "f", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203232
  description := "RUBI 1.3.3 #2"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:2" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#2"

/-- RUBI 1.3.3 #3 -/
def rule3 : CRule where
  id := "integration.rubi_1_3_3_r3"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "u") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "x"))) (.int (-1)))))]
  independent := ["u", "e", "a", "b", "f", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "x")))]
  priority := 203233
  description := "RUBI 1.3.3 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:3" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

/-- RUBI 1.3.3 #16 -/
def rule23_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r16"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "h", "i", "m", "d", "e", "f", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .ge (.int 0) (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))),
    .ne (.var "h") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203251
  description := "RUBI 1.3.3 #16"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:16" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#16"

/-- RUBI 1.3.3 #17 -/
def rule24_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r17"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "i", "m", "d", "e", "f", "a", "c", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .ge (.int 0) (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))),
    .ne (.var "g") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203252
  description := "RUBI 1.3.3 #17"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:17" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#17"

/-- RUBI 1.3.3 #18 -/
def rule25_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r18"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "h", "i", "m", "d", "e", "f", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ge (.int 0) (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))),
    .ne (.var "h") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203253
  description := "RUBI 1.3.3 #18"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:18" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#18"

/-- RUBI 1.3.3 #19 -/
def rule26_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r19"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "i", "m", "d", "e", "f", "a", "c", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ge (.int 0) (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))),
    .ne (.var "g") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203254
  description := "RUBI 1.3.3 #19"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:19" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#19"

/-- RUBI 1.4.3 #83 -/
def rule36 : CRule where
  id := "integration.rubi_1_4_3_r83"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203264
  description := "RUBI 1.4.3 #83"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:83" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#83"

/-- RUBI 1.3.3 #29 -/
def rule37 : CRule where
  id := "integration.rubi_1_3_3_r29"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203265
  description := "RUBI 1.3.3 #29"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:29" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#29"

/-- RUBI 1.3.3 #30 -/
def rule38 : CRule where
  id := "integration.rubi_1_3_3_r30"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 9) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "e") (.int (-1))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203266
  description := "RUBI 1.3.3 #30"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:30" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#30"

/-- RUBI 1.4.3 #87 -/
def rule40 : CRule where
  id := "integration.rubi_1_4_3_r87"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:87"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.var "c") (.var "f")) (.int (-1))))) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.int 3) (.app2 .mul (.int 2) (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.var "c") (.var "f")) (.int (-1)))))) (.var "a")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.var "c") (.var "f")) (.int (-1))))) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.pow (.var "d") (.int 4))) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 22)) (.var "a")) (.pow (.var "d") (.int 3)))))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203268
  description := "RUBI 1.4.3 #87"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:87" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#87"

/-- RUBI 1.3.3 #32 -/
def rule41 : CRule where
  id := "integration.rubi_1_3_3_r32"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.pow (.var "d") (.int 4))) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 22)) (.var "a")) (.pow (.var "d") (.int 3))))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 22)) (.var "a")) (.pow (.var "d") (.int 3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.pow (.var "d") (.int 4))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.pow (.var "d") (.int 4))) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 22)) (.var "a")) (.pow (.var "d") (.int 3)))))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203269
  description := "RUBI 1.3.3 #32"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:32" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#32"

/-- RUBI 1.4.3 #89 -/
def rule43 : CRule where
  id := "integration.rubi_1_4_3_r89"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:89"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.int 2))) (.var "f")) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "x"))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))))) (.var "x"))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.int 7) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.app2 .root (.int 3) (.int 2)))) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.int 5) (.app2 .mul (.int 3) (.app2 .root (.int 3) (.int 2))))) (.var "a")) (.pow (.var "f") (.int 3)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.int 5) (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.app2 .root (.int 3) (.int 2))))) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203270
  description := "RUBI 1.4.3 #89"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:89" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#89"

/-- RUBI 1.4.3 #90 -/
def rule44 : CRule where
  id := "integration.rubi_1_4_3_r90"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:90"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.app2 .root (.app2 .add (.int 2) (.app2 .root (.int 3) (.int 2))) (.int 2))) (.var "f")) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1))))) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.var "c") (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.app2 .mul (.var "c") (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))))) (.var "x"))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.int 7) (.app2 .mul (.int 4) (.app2 .root (.int 3) (.int 2)))) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.int 5) (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.app2 .root (.int 3) (.int 2))))) (.var "a")) (.pow (.var "f") (.int 3)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.int 5) (.app2 .mul (.int 3) (.app2 .root (.int 3) (.int 2))))) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203271
  description := "RUBI 1.4.3 #90"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:90" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#90"

/-- RUBI 1.4.3 #91 -/
def rule45 : CRule where
  id := "integration.rubi_1_4_3_r91"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "e") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "e") (.int 3))) (.pow (.var "f") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "f") (.int 6)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203272
  description := "RUBI 1.4.3 #91"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:91" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#91"

/-- RUBI 1.3.3 #33 -/
def rule46 : CRule where
  id := "integration.rubi_1_3_3_r33"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "g")) (.var "h")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e")) (.var "h")))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "x")) (.pow (.var "g") (.int (-1))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "h", "c", "d", "e", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e")) (.var "h"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "g") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.var "a")) (.pow (.var "h") (.int 3)))) (.int 0),
    .eq (.app2 .add (.pow (.var "g") (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "h"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203273
  description := "RUBI 1.3.3 #33"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:33" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#33"

/-- RUBI 1.3.3 #37 -/
def rule50 : CRule where
  id := "integration.rubi_1_3_3_r37"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:37"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 4) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "c")) (.int (-1)))) (.app2 .mul (.app1 .ln (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 7) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "c")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.app1 .ln (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 7) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "c")) (.int (-1)))))
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203277
  description := "RUBI 1.3.3 #37"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:37" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#37"

/-- RUBI 1.3.3 #38 -/
def rule51 : CRule where
  id := "integration.rubi_1_3_3_r38"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203278
  description := "RUBI 1.3.3 #38"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:38" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#38"

/-- RUBI 1.3.3 #39 -/
def rule52 : CRule where
  id := "integration.rubi_1_3_3_r39"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "f")) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "f")) (.app1 .ln (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "d")) (.int (-1)))))
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203279
  description := "RUBI 1.3.3 #39"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:39" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#39"

/-- RUBI 1.3.3 #40 -/
def rule53 : CRule where
  id := "integration.rubi_1_3_3_r40"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203280
  description := "RUBI 1.3.3 #40"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:40" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#40"

/-- RUBI 1.3.3 #41 -/
def rule54 : CRule where
  id := "integration.rubi_1_3_3_r41"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203281
  description := "RUBI 1.3.3 #41"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:41" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#41"

/-- RUBI 1.4.3 #99 -/
def rule55 : CRule where
  id := "integration.rubi_1_4_3_r99"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:99"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 3) (.int 2))) (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.var "c") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.var "c") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .ln (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x")) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.var "c") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "d")) (.app1 .ln (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.var "c") (.int 2))) (.int (-1)))))
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203282
  description := "RUBI 1.4.3 #99"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:99" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#99"

/-- RUBI 1.3.3 #48 -/
def rule62 : CRule where
  id := "integration.rubi_1_3_3_r48"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "c", "d", "n", "e", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203289
  description := "RUBI 1.3.3 #48"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:48" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#48"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #8 -/
def rule13_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r8"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "f") (.app2 .add (.var "j") (.app2 .mul (.var "k") (.app2 .root (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "f") (.var "j"))) (.app2 .mul (.app2 .mul (.var "f") (.var "k")) (.app2 .root (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["g", "h", "m", "u0", "u1", "f", "j", "k", "v0", "v1", "v2", "n"]
  conditions := [.eq (.app2 .add (.pow (.app2 .add (.app2 .mul (.var "u1") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.var "u0") (.app2 .mul (.var "f") (.var "j"))))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.pow (.var "k") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.var "v2") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "v1")) (.var "g")) (.var "h"))) (.app2 .mul (.var "v0") (.pow (.var "h") (.int 2)))))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0)),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203243
  description := "RUBI 1.3.3 #8"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:8" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#8"

/-- RUBI 1.3.3 #11 -/
def rule18_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r11"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:11"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))) (.var "p")))]
  independent := ["g", "h", "u0", "u1", "f", "v0", "v1", "v2", "n", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "u1") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "v2")) (.pow (.var "f") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "u1") (.int 0),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203246
  description := "RUBI 1.3.3 #11"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:11" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#11"

/-- RUBI 1.3.3 #20 -/
def rule27_miscellaneous : CRule where
  id := "integration.rubi_1_3_3_misc_r20"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.var "w2") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "f") (.app2 .add (.var "j") (.app2 .mul (.var "k") (.app2 .root (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.var "w2") (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "f") (.var "j"))) (.app2 .mul (.app2 .mul (.var "f") (.var "k")) (.app2 .root (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n"))))]
  independent := ["w0", "w1", "w2", "m", "u0", "u1", "f", "j", "k", "v0", "v1", "v2", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "u1") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "v2")) (.pow (.var "f") (.int 2))) (.pow (.var "k") (.int 2)))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0)),
    .ne (.var "w2") (.int 0),
    .or (.ne (.var "w0") (.int 0)) (.ne (.var "w1") (.int 0)),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203255
  description := "RUBI 1.3.3 #20"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:20" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#20"

end

end OSR.Rubi.S1_4_3
