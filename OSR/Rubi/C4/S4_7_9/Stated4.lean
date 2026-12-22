module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.9 Active trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_7_9

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.9 #23 -/
def rule23 : CRule where
  id := "integration.rubi_4_7_9_r23"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205794
  description := "RUBI 4.7.9 #23"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:23" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #24 -/
def rule24 : CRule where
  id := "integration.rubi_4_7_9_r24"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205795
  description := "RUBI 4.7.9 #24"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:24" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #33 -/
def rule33 : CRule where
  id := "integration.rubi_4_7_9_r33"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "p", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205804
  description := "RUBI 4.7.9 #33"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:33" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#33"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #34 -/
def rule34 : CRule where
  id := "integration.rubi_4_7_9_r34"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.fn "p" (.args [(.var "x")])))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.fn "p" (.args [(.var "x")])))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205805
  description := "RUBI 4.7.9 #34"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:34" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#34"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #35 -/
def rule35 : CRule where
  id := "integration.rubi_4_7_9_r35"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205806
  description := "RUBI 4.7.9 #35"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:35" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#35"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #36 -/
def rule36 : CRule where
  id := "integration.rubi_4_7_9_r36"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205807
  description := "RUBI 4.7.9 #36"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:36" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#36"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #37 -/
def rule37 : CRule where
  id := "integration.rubi_4_7_9_r37"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "p", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205808
  description := "RUBI 4.7.9 #37"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:37" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#37"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #38 -/
def rule38 : CRule where
  id := "integration.rubi_4_7_9_r38"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "p", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205809
  description := "RUBI 4.7.9 #38"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:38" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #103 -/
def rule51 : CRule where
  id := "integration.rubi_4_7_9_r103"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:103"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .sin (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n")))]
  independent := ["u0", "u1", "u2", "u3", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 205822
  description := "RUBI 4.7.9 #103"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:103" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#103"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #104 -/
def rule52 : CRule where
  id := "integration.rubi_4_7_9_r104"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:104"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .cos (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n")))]
  independent := ["u0", "u1", "u2", "u3", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 205823
  description := "RUBI 4.7.9 #104"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:104" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#104"

/-- The heads `rule52` uses, with their registered meanings. -/
noncomputable def rule52.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #60 -/
def rule62 : CRule where
  id := "integration.rubi_4_7_9_r60"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.int (-1)) (.var "I1")) (.app2 .mul (.app1 .cos (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205833
  description := "RUBI 4.7.9 #60"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:60" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#60"

/-- The heads `rule62` uses, with their registered meanings. -/
noncomputable def rule62.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #61 -/
def rule63 : CRule where
  id := "integration.rubi_4_7_9_r61"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.int (-1)) (.var "I1")) (.app2 .mul (.app1 .cos (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205834
  description := "RUBI 4.7.9 #61"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:61" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#61"

/-- The heads `rule63` uses, with their registered meanings. -/
noncomputable def rule63.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #62 -/
def rule64 : CRule where
  id := "integration.rubi_4_7_9_r62"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app1 .sin (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205835
  description := "RUBI 4.7.9 #62"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:62" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#62"

/-- The heads `rule64` uses, with their registered meanings. -/
noncomputable def rule64.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #63 -/
def rule65 : CRule where
  id := "integration.rubi_4_7_9_r63"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "k"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205836
  description := "RUBI 4.7.9 #63"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:63" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#63"

/-- The heads `rule65` uses, with their registered meanings. -/
noncomputable def rule65.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #64 -/
def rule66 : CRule where
  id := "integration.rubi_4_7_9_r64"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "k")) (.var "I1")) (.app2 .mul (.app1 .sin (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205837
  description := "RUBI 4.7.9 #64"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:64" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#64"

/-- The heads `rule66` uses, with their registered meanings. -/
noncomputable def rule66.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #65 -/
def rule67 : CRule where
  id := "integration.rubi_4_7_9_r65"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "k")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "k"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205838
  description := "RUBI 4.7.9 #65"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:65" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#65"

/-- The heads `rule67` uses, with their registered meanings. -/
noncomputable def rule67.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #66 -/
def rule68 : CRule where
  id := "integration.rubi_4_7_9_r66"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.var "k")) (.var "I1")) (.app2 .mul (.app1 .cos (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cot (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .csc (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205839
  description := "RUBI 4.7.9 #66"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:66" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#66"

/-- The heads `rule68` uses, with their registered meanings. -/
noncomputable def rule68.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #67 -/
def rule69 : CRule where
  id := "integration.rubi_4_7_9_r67"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "k"))) (.var "I1")) (.app2 .mul (.app1 .cos (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .tan (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .sec (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 205840
  description := "RUBI 4.7.9 #67"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:67" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#67"

/-- The heads `rule69` uses, with their registered meanings. -/
noncomputable def rule69.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_7_9
