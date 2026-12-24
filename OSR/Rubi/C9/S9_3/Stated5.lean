module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.3 Miscellaneous integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S9_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.4 #3 -/
def rule3 : CRule where
  id := "integration.rubi_9_4_r3"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  priority := 208141
  description := "RUBI 9.4 #3"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:3" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #4 -/
def rule4 : CRule where
  id := "integration.rubi_9_4_r4"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "C"]
  priority := 208142
  description := "RUBI 9.4 #4"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:4" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #7 -/
def rule12 : CRule where
  id := "integration.rubi_9_4_r7"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))) (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.fn "w" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.var "n"))) (.fn "v" (.args [(.var "x")])))) (.var "p"))) (.fn "w" (.args [(.var "x")]))))]
  independent := ["m", "a", "n", "p"]
  conditions := [.int (.var "p")]
  priority := 208150
  description := "RUBI 9.4 #7"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:7" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#7"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #42 -/
def rule46 : CRule where
  id := "integration.rubi_9_3_r42"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "r") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "m") (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "m"))))]
  independent := ["a", "r", "b", "s", "m"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "b") (.int 0),
    .ne (.var "s") (.var "r"),
    .or (.or (.int (.var "m")) (.or (.nint (.var "r")) (.nint (.var "s")))) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "m")) (.or (.nint (.var "r")) (.nint (.var "s")))) (.int (.app2 .mul (.var "r") (.var "m")))]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))]
  priority := 208183
  description := "RUBI 9.3 #42"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#42"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S9_3
