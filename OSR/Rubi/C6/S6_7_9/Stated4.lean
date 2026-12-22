module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.9 Active hyperbolic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.9 #21 -/
def rule21 : CRule where
  id := "integration.rubi_6_7_9_r21"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206913
  description := "RUBI 6.7.9 #21"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:21" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #22 -/
def rule22 : CRule where
  id := "integration.rubi_6_7_9_r22"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206914
  description := "RUBI 6.7.9 #22"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:22" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#22"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #35 -/
def rule35 : CRule where
  id := "integration.rubi_6_7_9_r35"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "p", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206927
  description := "RUBI 6.7.9 #35"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:35" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#35"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #36 -/
def rule36 : CRule where
  id := "integration.rubi_6_7_9_r36"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "p", "a", "b"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206928
  description := "RUBI 6.7.9 #36"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:36" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#36"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #37 -/
def rule37 : CRule where
  id := "integration.rubi_6_7_9_r37"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206929
  description := "RUBI 6.7.9 #37"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:37" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#37"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #38 -/
def rule38 : CRule where
  id := "integration.rubi_6_7_9_r38"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "n", "a", "b"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206930
  description := "RUBI 6.7.9 #38"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:38" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #39 -/
def rule39 : CRule where
  id := "integration.rubi_6_7_9_r39"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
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
  priority := 206931
  description := "RUBI 6.7.9 #39"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:39" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#39"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #40 -/
def rule40 : CRule where
  id := "integration.rubi_6_7_9_r40"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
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
  priority := 206932
  description := "RUBI 6.7.9 #40"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:40" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#40"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #95 -/
def rule53 : CRule where
  id := "integration.rubi_6_7_9_r95"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:95"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .sinh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n")))]
  independent := ["u0", "u1", "u2", "u3", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 206945
  description := "RUBI 6.7.9 #95"
  provenance := migratedList "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:95" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#95"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #96 -/
def rule54 : CRule where
  id := "integration.rubi_6_7_9_r96"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:96"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .cosh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n")))]
  independent := ["u0", "u1", "u2", "u3", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 206946
  description := "RUBI 6.7.9 #96"
  provenance := migratedList "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:96" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#96"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #62 -/
def rule64 : CRule where
  id := "integration.rubi_6_7_9_r62"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cosh (.var "k"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206956
  description := "RUBI 6.7.9 #62"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:62" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#62"

/-- The heads `rule64` uses, with their registered meanings. -/
noncomputable def rule64.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #63 -/
def rule65 : CRule where
  id := "integration.rubi_6_7_9_r63"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app1 .cosh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206957
  description := "RUBI 6.7.9 #63"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:63" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#63"

/-- The heads `rule65` uses, with their registered meanings. -/
noncomputable def rule65.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #64 -/
def rule66 : CRule where
  id := "integration.rubi_6_7_9_r64"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app1 .sinh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206958
  description := "RUBI 6.7.9 #64"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:64" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#64"

/-- The heads `rule66` uses, with their registered meanings. -/
noncomputable def rule66.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #65 -/
def rule67 : CRule where
  id := "integration.rubi_6_7_9_r65"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sinh (.var "k"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206959
  description := "RUBI 6.7.9 #65"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:65" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#65"

/-- The heads `rule67` uses, with their registered meanings. -/
noncomputable def rule67.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #66 -/
def rule68 : CRule where
  id := "integration.rubi_6_7_9_r66"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.var "k")) (.var "I1")) (.app2 .mul (.app1 .sinh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206960
  description := "RUBI 6.7.9 #66"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:66" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#66"

/-- The heads `rule68` uses, with their registered meanings. -/
noncomputable def rule68.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #67 -/
def rule69 : CRule where
  id := "integration.rubi_6_7_9_r67"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.var "k")) (.var "I1")) (.app2 .mul (.app1 .sinh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206961
  description := "RUBI 6.7.9 #67"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:67" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#67"

/-- The heads `rule69` uses, with their registered meanings. -/
noncomputable def rule69.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #68 -/
def rule70 : CRule where
  id := "integration.rubi_6_7_9_r68"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.var "k")) (.var "I1")) (.app2 .mul (.app1 .cosh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .coth (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .csch (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206962
  description := "RUBI 6.7.9 #68"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:68" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#68"

/-- The heads `rule70` uses, with their registered meanings. -/
noncomputable def rule70.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #69 -/
def rule71 : CRule where
  id := "integration.rubi_6_7_9_r69"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.fn "w" (.args [(.var "x")])) (.var "k"))) (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app1 .sinh (.var "k")) (.var "I1")) (.app2 .mul (.app1 .cosh (.var "k")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .tanh (.fn "w" (.args [(.var "x")]))) (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.pow (.app1 .sech (.fn "w" (.args [(.var "x")]))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["k", "n"]
  conditions := [.gt (.var "n") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 206963
  description := "RUBI 6.7.9 #69"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:69" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#69"

/-- The heads `rule71` uses, with their registered meanings. -/
noncomputable def rule71.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S6_7_9
