module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.3 Miscellaneous integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S9_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.4 #1 -/
def rule1 : CRule where
  id := "integration.rubi_9_4_r1"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.var "c") (.var "x"))])))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 208139
  description := "RUBI 9.4 #1"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:1" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #2 -/
def rule2 : CRule where
  id := "integration.rubi_9_4_r2"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.var "c") (.var "x"))])))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 208140
  description := "RUBI 9.4 #2"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:2" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #3 -/
def rule3 : CRule where
  id := "integration.rubi_9_4_r3"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .or (.nint (.var "n")) (.ge (.int 0) (.var "n")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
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
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .or (.nint (.var "n")) (.ge (.int 0) (.var "n")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 208142
  description := "RUBI 9.4 #4"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:4" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #6 -/
def rule5 : CRule where
  id := "integration.rubi_9_3_r6"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.fn "y" (.args [(.var "x")])))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 208143
  description := "RUBI 9.3 #6"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:6" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#6"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #7 -/
def rule6 : CRule where
  id := "integration.rubi_9_3_r7"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 208144
  description := "RUBI 9.3 #7"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:7" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#7"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #8 -/
def rule7 : CRule where
  id := "integration.rubi_9_3_r8"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 208145
  description := "RUBI 9.3 #8"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:8" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#8"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #9 -/
def rule8 : CRule where
  id := "integration.rubi_9_3_r9"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "z" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m")))) (.int (-1)))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208146
  description := "RUBI 9.3 #9"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:9" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#9"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.4 #7 -/
def rule12 : CRule where
  id := "integration.rubi_9_4_r7"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))) (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.fn "w" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.var "n"))) (.fn "v" (.args [(.var "x")])))) (.var "p"))) (.fn "w" (.args [(.var "x")]))))]
  independent := ["m", "a", "n", "p"]
  conditions := [.int (.var "p"),
    .ge (.int 0) (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208150
  description := "RUBI 9.4 #7"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:7" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#7"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #14 -/
def rule13 : CRule where
  id := "integration.rubi_9_3_r14"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "y" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "y" (.args [(.var "x")])))) (.var "n")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208151
  description := "RUBI 9.3 #14"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:14" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#14"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #15 -/
def rule14 : CRule where
  id := "integration.rubi_9_3_r15"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "y" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "y" (.args [(.var "x")])))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.fn "y" (.args [(.var "x")])))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208152
  description := "RUBI 9.3 #15"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:15" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#15"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #16 -/
def rule15 : CRule where
  id := "integration.rubi_9_3_r16"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "y" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "y" (.args [(.var "x")])))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.fn "y" (.args [(.var "x")])))) (.var "p"))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.fn "y" (.args [(.var "x")])))) (.var "q")))
  result := (.app2 .mul (.var "q1") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q1", "a", "b", "m", "c", "d", "n", "e", "f", "p", "g", "h", "q"]
  conditions := [.ne (.var "q1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208153
  description := "RUBI 9.3 #16"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:16" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#16"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #17 -/
def rule16 : CRule where
  id := "integration.rubi_9_3_r17"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "q")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")])))),
    ("I2", (.pow (.var "x") (.var "n")))]
  substs := [("I2", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "n"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208154
  description := "RUBI 9.3 #17"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:17" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#17"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #18 -/
def rule17 : CRule where
  id := "integration.rubi_9_3_r18"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "n", "p"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208155
  description := "RUBI 9.3 #18"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:18" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#18"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #63 -/
def rule18 : CRule where
  id := "integration.rubi_9_3_r63"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:63"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.var "r") (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "r", "m", "a", "b", "n", "p"]
  conditions := [.ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208156
  description := "RUBI 9.3 #63"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:63" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#63"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #19 -/
def rule19 : CRule where
  id := "integration.rubi_9_3_r19"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208157
  description := "RUBI 9.3 #19"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:19" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #20 -/
def rule20 : CRule where
  id := "integration.rubi_9_3_r20"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.fn "y" (.args [(.var "x")])) (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "A", "B", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "q") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208158
  description := "RUBI 9.3 #20"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:20" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #21 -/
def rule21 : CRule where
  id := "integration.rubi_9_3_r21"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.fn "y" (.args [(.var "x")])) (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "A", "B", "n", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "q") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208159
  description := "RUBI 9.3 #21"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:21" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #64 -/
def rule22 : CRule where
  id := "integration.rubi_9_3_r64"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:64"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.var "r") (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "r", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208160
  description := "RUBI 9.3 #64"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:64" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#64"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #65 -/
def rule23 : CRule where
  id := "integration.rubi_9_3_r65"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:65"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.var "r") (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.fn "y" (.args [(.var "x")])) (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "r", "m", "A", "B", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208161
  description := "RUBI 9.3 #65"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:65" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#65"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #66 -/
def rule24 : CRule where
  id := "integration.rubi_9_3_r66"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:66"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.var "r") (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.fn "y" (.args [(.var "x")])) (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "r", "m", "A", "B", "n", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208162
  description := "RUBI 9.3 #66"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:66" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#66"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #22 -/
def rule25 : CRule where
  id := "integration.rubi_9_3_r22"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "n", "m", "c", "d", "p"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208163
  description := "RUBI 9.3 #22"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:22" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#22"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #23 -/
def rule26 : CRule where
  id := "integration.rubi_9_3_r23"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "q")))
  result := (.app2 .mul (.var "q1") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q1", "a", "b", "n", "m", "c", "d", "p", "e", "f", "q"]
  conditions := [.ne (.var "q1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208164
  description := "RUBI 9.3 #23"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:23" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#23"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #24 -/
def rule27 : CRule where
  id := "integration.rubi_9_3_r24"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))
  result := (.app2 .mul (.app2 .mul (.var "q") (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.pow (.app1 .ln (.var "F")) (.int (-1))))
  independent := ["q", "F"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208165
  description := "RUBI 9.3 #24"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:24" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#24"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #25 -/
def rule28 : CRule where
  id := "integration.rubi_9_3_r25"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.var "x"))))]
  substs := [("I1", (.fn "v" (.args [(.var "x")])))]
  independent := ["q", "m", "F"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208166
  description := "RUBI 9.3 #25"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:25" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#25"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #26 -/
def rule29 : CRule where
  id := "integration.rubi_9_3_r26"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.fn "w" (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.fn "v" (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "p")))) (.var "m")))
  result := (.app2 .mul (.var "k") (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "p")))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.fn "v" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))))]
  independent := ["k", "a", "b", "p", "m"]
  conditions := [.int (.var "p"),
    .ne (.var "k") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 208167
  description := "RUBI 9.3 #26"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:26" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#26"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #27 -/
def rule30 : CRule where
  id := "integration.rubi_9_3_r27"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "p")) (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "p") (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1))))))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "r") (.int 1))) (.fn "w" (.args [(.var "x")]))))]
  independent := ["k", "p", "q", "a", "b", "m", "r"]
  conditions := [.eq (.var "p") (.app2 .mul (.var "q") (.app2 .add (.var "r") (.int 1))),
    .ne (.var "r") (.int (-1)),
    .int (.app2 .mul (.var "p") (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1)))),
    .ne (.var "k") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 208168
  description := "RUBI 9.3 #27"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:27" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#27"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #28 -/
def rule31 : CRule where
  id := "integration.rubi_9_3_r28"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "r"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "s")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "p")) (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "p") (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1))))))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "r") (.int 1))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .add (.var "s") (.int 1)))))]
  independent := ["k", "p", "q", "a", "b", "m", "r", "s"]
  conditions := [.eq (.app2 .mul (.var "p") (.app2 .add (.var "s") (.int 1))) (.app2 .mul (.var "q") (.app2 .add (.var "r") (.int 1))),
    .ne (.var "r") (.int (-1)),
    .int (.app2 .mul (.var "p") (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1)))),
    .ne (.var "k") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 208169
  description := "RUBI 9.3 #28"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:28" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#28"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #29 -/
def rule32 : CRule where
  id := "integration.rubi_9_3_r29"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.var "k") (.var "p")) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.fn "v" (.args [(.var "x")])) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .add (.app2 .mul (.var "m") (.var "q")) (.int 1)))))]
  independent := ["k", "p", "q", "a", "b", "m"]
  conditions := [.eq (.app2 .add (.var "p") (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.int 1)))) (.int 0),
    .int (.var "p"),
    .int (.var "m"),
    .ne (.var "k") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 208170
  description := "RUBI 9.3 #29"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:29" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#29"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #30 -/
def rule34 : CRule where
  id := "integration.rubi_9_3_r30"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.var "q")) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1))) (.fn "w" (.args [(.var "x")]))))]
  independent := ["k", "p", "q", "a", "b", "m", "r"]
  conditions := [.eq (.app2 .add (.var "p") (.app2 .mul (.var "q") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1)))) (.int 0),
    .int (.var "q"),
    .int (.var "m"),
    .ne (.var "k") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 208171
  description := "RUBI 9.3 #30"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:30" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#30"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #31 -/
def rule35 : CRule where
  id := "integration.rubi_9_3_r31"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "s")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.var "q")) (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "q") (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1))))))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.int 1))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .add (.var "s") (.int 1)))))]
  independent := ["k", "p", "q", "a", "b", "m", "s"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.var "s") (.int 1))) (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.int 1)))) (.int 0),
    .ne (.var "s") (.int (-1)),
    .int (.app2 .mul (.var "q") (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1)))),
    .int (.var "m"),
    .ne (.var "k") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 208172
  description := "RUBI 9.3 #31"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:31" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#31"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #32 -/
def rule36 : CRule where
  id := "integration.rubi_9_3_r32"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "r"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "s")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.var "q")) (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "q") (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1))))))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .add (.var "s") (.int 1)))))]
  independent := ["k", "p", "q", "a", "b", "m", "r", "s"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.var "s") (.int 1))) (.app2 .mul (.var "q") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1)))) (.int 0),
    .ne (.var "s") (.int (-1)),
    .int (.app2 .mul (.var "q") (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1)))),
    .int (.var "m"),
    .ne (.var "k") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 208173
  description := "RUBI 9.3 #32"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:32" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#32"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.3 #34 -/
def rule38 : CRule where
  id := "integration.rubi_9_3_r34"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:34"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0)]
  priority := 208175
  description := "RUBI 9.3 #34"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:34" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#34"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #35 -/
def rule39 : CRule where
  id := "integration.rubi_9_3_r35"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:35"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d"))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)]
  priority := 208176
  description := "RUBI 9.3 #35"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:35" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#35"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #9 -/
def rule40 : CRule where
  id := "integration.rubi_9_4_r9"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .mul (.var "q") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.var "p")))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .mul (.var "p") (.var "q")))))]
  independent := ["a", "m", "n", "q", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208177
  description := "RUBI 9.4 #9"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:9" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#9"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #10 -/
def rule41 : CRule where
  id := "integration.rubi_9_4_r10"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "m", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208178
  description := "RUBI 9.4 #10"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:10" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#10"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #11 -/
def rule42 : CRule where
  id := "integration.rubi_9_4_r11"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))))]
  independent := ["a", "m", "p"]
  conditions := [.nint (.var "p"),
    .or (.ne (.var "a") (.int 1)) (.ne (.var "m") (.int 1)),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208179
  description := "RUBI 9.4 #11"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:11" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#11"

/-- The heads `rule42` uses, with their registered meanings. -/
noncomputable def rule42.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #12 -/
def rule43 : CRule where
  id := "integration.rubi_9_4_r12"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1))))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "b") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208180
  description := "RUBI 9.4 #12"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:12" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#12"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #42 -/
def rule46 : CRule where
  id := "integration.rubi_9_3_r42"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "r") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "m") (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "m"))))]
  independent := ["a", "r", "b", "s", "m"]
  conditions := [.nint (.var "m"),
    .gt (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "s") (.int 0),
    .int (.fn "k" (.args [(.var "m")]))]
  priority := 208183
  description := "RUBI 9.3 #42"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#42"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #43 -/
def rule47 : CRule where
  id := "integration.rubi_9_3_r43"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208184
  description := "RUBI 9.3 #43"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:43" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#43"

/-- The heads `rule47` uses, with their registered meanings. -/
noncomputable def rule47.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #46 -/
def rule50 : CRule where
  id := "integration.rubi_9_3_r46"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208187
  description := "RUBI 9.3 #46"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:46" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#46"

/-- The heads `rule50` uses, with their registered meanings. -/
noncomputable def rule50.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #48 -/
def rule52 : CRule where
  id := "integration.rubi_9_3_r48"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:48"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "f" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208189
  description := "RUBI 9.3 #48"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:48" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#48"

/-- The heads `rule52` uses, with their registered meanings. -/
noncomputable def rule52.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #49 -/
def rule53 : CRule where
  id := "integration.rubi_9_3_r49"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.pow (.app2 .mul (.var "c") (.var "x")) (.var "k"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "k") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.var "x")) (.var "k")))]
  independent := ["c", "k"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 208190
  description := "RUBI 9.3 #49"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:49" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#49"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #50 -/
def rule54 : CRule where
  id := "integration.rubi_9_3_r50"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:50"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.pow (.var "x") (.var "k"))])) (.pow (.var "x") (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "k") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "k") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))))]
  substs := [("I1", (.pow (.var "x") (.var "k")))]
  independent := ["k", "m"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.app2 .mul (.int (-1)) (.int 1)),
    .int (.var "k"),
    .gt (.var "k") (.int 1),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "k") (.int (-1)))),
    .ne (.var "m") (.int 0)]
  priority := 208191
  description := "RUBI 9.3 #50"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:50" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#50"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #51 -/
def rule55 : CRule where
  id := "integration.rubi_9_3_r51"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:51"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Fx" (.args [(.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])))]))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["m"]
  conditions := [.rat (.var "m"),
    .nint (.var "m")]
  priority := 208192
  description := "RUBI 9.3 #51"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:51" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#51"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 9.3 #52 -/
def rule56 : CRule where
  id := "integration.rubi_9_3_r52"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:52"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.var "x"), (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))]))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "f" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "a") (.int 2))) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))), (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.app2 .root (.var "a") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1))))])) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.app2 .root (.var "a") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.var "a") (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 208193
  description := "RUBI 9.3 #52"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:52" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#52"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #53 -/
def rule57 : CRule where
  id := "integration.rubi_9_3_r53"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:53"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.var "x"), (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))]))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "f" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "c") (.int 2))) (.var "x"))) (.int (-1)))), (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .root (.var "c") (.int 2))) (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "c") (.int 2))) (.var "x"))) (.int (-1))))])) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .root (.var "c") (.int 2))) (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "c") (.int 2))) (.var "x"))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0),
    .gt (.var "c") (.int 0)]
  priority := 208194
  description := "RUBI 9.3 #53"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:53" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#53"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #54 -/
def rule58 : CRule where
  id := "integration.rubi_9_3_r54"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:54"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.var "x"), (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))]))
  result := (.app2 .mul (.int 2) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))) (.var "x")) (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1))))])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2))) (.var "x")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.int 0) (.var "c")]
  priority := 208195
  description := "RUBI 9.3 #54"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:54" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#54"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := []

/-- RUBI 9.3 #56 -/
def rule60 : CRule where
  id := "integration.rubi_9_3_r56"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.app2 .mul (.int 4) (.var "k")) (.pow (.var "n") (.int (-1)))))) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.int (-1))))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.int 1),
    .eq (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208197
  description := "RUBI 9.3 #56"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:56" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#56"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.finiteSum]

/-- RUBI 9.3 #57 -/
def rule61 : CRule where
  id := "integration.rubi_9_3_r57"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.pow (.var "n") (.int (-1)))))) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.int (-1))))) (.int (-1))))]) (.args [(.int 1), (.var "n")])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208198
  description := "RUBI 9.3 #57"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:57" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#57"

/-- The heads `rule61` uses, with their registered meanings. -/
noncomputable def rule61.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.finiteSum]

/-- RUBI 9.4 #21 -/
def rule62 : CRule where
  id := "integration.rubi_9_4_r21"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.fn "u" (.args [(.var "x")]))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "u" (.args [(.var "x")])) (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.fn "u" (.args [(.var "x")]))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "u" (.args [(.var "x")])) (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208199
  description := "RUBI 9.4 #21"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:21" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#21"

/-- The heads `rule62` uses, with their registered meanings. -/
noncomputable def rule62.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 9.3 #62 -/
def rule67 : CRule where
  id := "integration.rubi_9_3_r62"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:62"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0)]
  priority := 208204
  description := "RUBI 9.3 #62"
  provenance := migratedList "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:62" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#62"

/-- The heads `rule67` uses, with their registered meanings. -/
noncomputable def rule67.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S9_3
