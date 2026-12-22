module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.2 Piecewise linear functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S9_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.2 #1 -/
def rule1 : CRule where
  id := "integration.rubi_9_2_piec_r1"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.fn "u" (.args [(.var "x")])) (.var "m"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "m")))]
  substs := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["m"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0)]
  priority := 208120
  description := "RUBI 9.2 #1"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:1" "9 Miscellaneous/9.2 Piecewise linear functions.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #2 -/
def rule2 : CRule where
  id := "integration.rubi_9_2_piec_r2"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "x")) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208121
  description := "RUBI 9.2 #2"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:2" "9 Miscellaneous/9.2 Piecewise linear functions.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #3 -/
def rule3 : CRule where
  id := "integration.rubi_9_2_piec_r3"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .gt (.var "n") (.int 0),
    .ne (.var "n") (.int 1),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208122
  description := "RUBI 9.2 #3"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:3" "9 Miscellaneous/9.2 Piecewise linear functions.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #4 -/
def rule4 : CRule where
  id := "integration.rubi_9_2_piec_r4"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208123
  description := "RUBI 9.2 #4"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:4" "9 Miscellaneous/9.2 Piecewise linear functions.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #5 -/
def rule5 : CRule where
  id := "integration.rubi_9_2_piec_r5"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2))) (.int (-1))))
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))), (.int 0)]) (.args [])]
  priority := 208124
  description := "RUBI 9.2 #5"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:5" "9 Miscellaneous/9.2 Piecewise linear functions.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.above, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #6 -/
def rule6 : CRule where
  id := "integration.rubi_9_2_piec_r6"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.app1 .arctanh (.app2 .mul (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2))) (.int (-1))))
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.int 0), (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1))))]) (.args [])]
  priority := 208125
  description := "RUBI 9.2 #6"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:6" "9 Miscellaneous/9.2 Piecewise linear functions.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.above, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #7 -/
def rule7 : CRule where
  id := "integration.rubi_9_2_piec_r7"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .gt (.int (-1)) (.var "n"),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208126
  description := "RUBI 9.2 #7"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:7" "9 Miscellaneous/9.2 Piecewise linear functions.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #8 -/
def rule8 : CRule where
  id := "integration.rubi_9_2_piec_r8"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.int 1), (.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "n") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1))))])))
  independent := ["n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .nint (.var "n"),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208127
  description := "RUBI 9.2 #8"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:8" "9 Miscellaneous/9.2 Piecewise linear functions.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #9 -/
def rule9 : CRule where
  id := "integration.rubi_9_2_piec_r9"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))))
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))), (.int 0)]) (.args [])]
  priority := 208128
  description := "RUBI 9.2 #9"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:9" "9 Miscellaneous/9.2 Piecewise linear functions.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.above, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #10 -/
def rule10 : CRule where
  id := "integration.rubi_9_2_piec_r10"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))))
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.int 0), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])))]) (.args [])]
  priority := 208129
  description := "RUBI 9.2 #10"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:10" "9 Miscellaneous/9.2 Piecewise linear functions.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.above, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #11 -/
def rule11 : CRule where
  id := "integration.rubi_9_2_piec_r11"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1))))
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208130
  description := "RUBI 9.2 #11"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:11" "9 Miscellaneous/9.2 Piecewise linear functions.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #12 -/
def rule12 : CRule where
  id := "integration.rubi_9_2_piec_r12"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "n")) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int (-1)),
    .or (.or (.gt (.int (-1)) (.var "m")) (.int (.var "n"))) (.int (.var "m")),
    .or (.or (.gt (.int (-1)) (.var "m")) (.int (.var "n"))) (.gt (.int 0) (.var "m")),
    .or (.or (.or (.gt (.int (-1)) (.var "m")) (.gt (.var "m") (.int 0))) (.nint (.var "m"))) (.gt (.int 0) (.var "m")),
    .or (.or (.or (.gt (.int (-1)) (.var "m")) (.gt (.var "m") (.int 0))) (.nint (.var "m"))) (.nint (.var "n")),
    .or (.or (.or (.gt (.int (-1)) (.var "m")) (.ge (.var "m") (.var "n"))) (.nint (.var "m"))) (.gt (.int 0) (.var "m")),
    .or (.or (.or (.gt (.int (-1)) (.var "m")) (.ge (.var "m") (.var "n"))) (.nint (.var "m"))) (.nint (.var "n")),
    .or (.gt (.var "n") (.int 0)) (.int (.var "m")),
    .or (.gt (.var "n") (.int 0)) (.gt (.int 0) (.var "m")),
    .or (.gt (.var "n") (.int 0)) (.nint (.var "n")),
    .or (.or (.or (.or (.nint (.app2 .add (.var "m") (.var "n"))) (.ge (.app2 .add (.var "m") (.var "n")) (.int (-2)))) (.nrat (.var "m"))) (.int (.var "m"))) (.int (.var "n")),
    .or (.or (.or (.or (.nint (.app2 .add (.var "m") (.var "n"))) (.ge (.app2 .add (.var "m") (.var "n")) (.int (-2)))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "m")) (.int 1)))) (.int (.var "n"))) (.int (.var "m")),
    .or (.or (.or (.or (.nint (.app2 .add (.var "m") (.var "n"))) (.ge (.app2 .add (.var "m") (.var "n")) (.int (-2)))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "m")) (.int 1)))) (.int (.var "n"))) (.gt (.int 0) (.var "m")),
    .or (.or (.or (.or (.or (.nint (.app2 .add (.var "m") (.var "n"))) (.ge (.app2 .add (.var "m") (.var "n")) (.int (-2)))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "m")) (.int 1)))) (.gt (.var "m") (.int 0))) (.nint (.var "m"))) (.gt (.int 0) (.var "m")),
    .or (.or (.or (.or (.or (.nint (.app2 .add (.var "m") (.var "n"))) (.ge (.app2 .add (.var "m") (.var "n")) (.int (-2)))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "m")) (.int 1)))) (.gt (.var "m") (.int 0))) (.nint (.var "m"))) (.nint (.var "n")),
    .or (.or (.or (.or (.or (.nint (.app2 .add (.var "m") (.var "n"))) (.ge (.app2 .add (.var "m") (.var "n")) (.int (-2)))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "m")) (.int 1)))) (.ge (.var "m") (.var "n"))) (.nint (.var "m"))) (.gt (.int 0) (.var "m")),
    .or (.or (.or (.or (.or (.nint (.app2 .add (.var "m") (.var "n"))) (.ge (.app2 .add (.var "m") (.var "n")) (.int (-2)))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "m")) (.int 1)))) (.ge (.var "m") (.var "n"))) (.nint (.var "m"))) (.nint (.var "n")),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208131
  description := "RUBI 9.2 #12"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:12" "9 Miscellaneous/9.2 Piecewise linear functions.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #13 -/
def rule13 : CRule where
  id := "integration.rubi_9_2_piec_r13"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .or (.or (.nint (.var "m")) (.ge (.int 0) (.var "m"))) (.int (.var "n")),
    .or (.or (.nint (.var "m")) (.ge (.int 0) (.var "m"))) (.ge (.var "m") (.var "n")),
    .or (.nint (.app2 .add (.var "m") (.var "n"))) (.ge (.app2 .add (.var "m") (.var "n")) (.int (-2))),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .ne (.var "m") (.int 0)]
  priority := 208132
  description := "RUBI 9.2 #13"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:13" "9 Miscellaneous/9.2 Piecewise linear functions.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #14 -/
def rule14 : CRule where
  id := "integration.rubi_9_2_piec_r14"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .nrat (.var "n"),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .ne (.var "m") (.int 0)]
  priority := 208133
  description := "RUBI 9.2 #14"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:14" "9 Miscellaneous/9.2 Piecewise linear functions.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #15 -/
def rule15 : CRule where
  id := "integration.rubi_9_2_piec_r15"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .ne (.var "n") (.int 0)]
  priority := 208134
  description := "RUBI 9.2 #15"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:15" "9 Miscellaneous/9.2 Piecewise linear functions.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #16 -/
def rule16 : CRule where
  id := "integration.rubi_9_2_piec_r16"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .nrat (.var "m"),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .ne (.var "n") (.int 0)]
  priority := 208135
  description := "RUBI 9.2 #16"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:16" "9 Miscellaneous/9.2 Piecewise linear functions.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #17 -/
def rule17 : CRule where
  id := "integration.rubi_9_2_piec_r17"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.var "m"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "m")), (.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "n") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1))))])))
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .nint (.var "m"),
    .nint (.var "n"),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208136
  description := "RUBI 9.2 #17"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:17" "9 Miscellaneous/9.2 Piecewise linear functions.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #18 -/
def rule18 : CRule where
  id := "integration.rubi_9_2_piec_r18"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "n")) (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["n", "a", "b"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208137
  description := "RUBI 9.2 #18"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:18" "9 Miscellaneous/9.2 Piecewise linear functions.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #19 -/
def rule20 : CRule where
  id := "integration.rubi_9_2_r19"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "n")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["n", "a", "b", "m"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 208138
  description := "RUBI 9.2 #19"
  provenance := migratedList "rubi:9 Miscellaneous/9.2 Piecewise linear functions:19" "9 Miscellaneous/9.2 Piecewise linear functions.m#19"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

end

end OSR.Rubi.S9_2
