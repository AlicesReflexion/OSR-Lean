module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.PolyLog
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.5 Miscellaneous logarithms: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.5 #33 -/
def rule1 : CRule where
  id := "integration.rubi_3_5_r33"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:33"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.app1 .ln (.fn "v" (.args [(.var "x")]))))
  result := (.app2 .mul (.var "q") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))])))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 203719
  description := "RUBI 3.5 #33"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:33" "3 Logarithms/3.5 Miscellaneous logarithms.m#33"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.derivative]

/-- RUBI 3.5 #34 -/
def rule2 : CRule where
  id := "integration.rubi_3_5_r34"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "u" (.args [(.var "x")]))))) (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")])))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "q") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "u" (.args [(.var "x")])))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["a", "b", "q"]
  conditions := [.ne (.var "q") (.int 0),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  priority := 203720
  description := "RUBI 3.5 #34"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:34" "3 Logarithms/3.5 Miscellaneous logarithms.m#34"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 3.5 #4 -/
def rule6 : CRule where
  id := "integration.rubi_3_5_r4"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203724
  description := "RUBI 3.5 #4"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:4" "3 Logarithms/3.5 Miscellaneous logarithms.m#4"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative]

/-- RUBI 3.5 #5 -/
def rule7 : CRule where
  id := "integration.rubi_3_5_r5"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "n", "d", "e"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203725
  description := "RUBI 3.5 #5"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5" "3 Logarithms/3.5 Miscellaneous logarithms.m#5"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative]

/-- RUBI 3.5 #6 -/
def rule8 : CRule where
  id := "integration.rubi_3_5_r6"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .or (.eq (.var "n") (.int 1)) (.int (.var "m")),
    .ne (.var "m") (.int (-1)),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203726
  description := "RUBI 3.5 #6"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:6" "3 Logarithms/3.5 Miscellaneous logarithms.m#6"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative]

/-- RUBI 3.5 #35 -/
def rule9 : CRule where
  id := "integration.rubi_3_5_r35"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:35"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "n")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "n"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["c", "n", "d", "e"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203727
  description := "RUBI 3.5 #35"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:35" "3 Logarithms/3.5 Miscellaneous logarithms.m#35"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative]

/-- RUBI 3.5 #36 -/
def rule10 : CRule where
  id := "integration.rubi_3_5_r36"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:36"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .add (.var "Px0") (.app2 .mul (.var "Px1") (.var "x"))) (.app2 .mul (.var "Px2") (.pow (.var "x") (.int 2)))) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .add (.var "Px0") (.app2 .mul (.var "Px1") (.var "x"))) (.app2 .mul (.var "Px2") (.pow (.var "x") (.int 2)))) (.var "n"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.app2 .add (.var "Px1") (.app2 .mul (.var "Px2") (.app2 .mul (.int 2) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "Px0") (.app2 .mul (.var "Px1") (.var "x"))) (.app2 .mul (.var "Px2") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["c", "Px0", "Px1", "Px2", "n", "Qx0", "Qx1", "Qx2"]
  conditions := [.eq (.app2 .mul (.var "Px0") (.var "Qx1")) (.app2 .mul (.var "Px1") (.var "Qx0")),
    .eq (.app2 .mul (.var "Px0") (.var "Qx2")) (.app2 .mul (.var "Px2") (.var "Qx0")),
    .eq (.app2 .mul (.var "Px1") (.var "Qx2")) (.app2 .mul (.var "Px2") (.var "Qx1")),
    .ne (.var "Qx2") (.int 0),
    .or (.ne (.var "Qx0") (.int 0)) (.ne (.var "Qx1") (.int 0)),
    .ne (.var "Px2") (.int 0),
    .or (.ne (.var "Px0") (.int 0)) (.ne (.var "Px1") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203728
  description := "RUBI 3.5 #36"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:36" "3 Logarithms/3.5 Miscellaneous logarithms.m#36"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #37 -/
def rule11 : CRule where
  id := "integration.rubi_3_5_r37"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")) (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["a", "b", "c", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P1" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q1" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203729
  description := "RUBI 3.5 #37"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:37" "3 Logarithms/3.5 Miscellaneous logarithms.m#37"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 3.5 #38 -/
def rule12 : CRule where
  id := "integration.rubi_3_5_r38"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))))]
  independent := ["a", "b", "c", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P1" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q1" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203730
  description := "RUBI 3.5 #38"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:38" "3 Logarithms/3.5 Miscellaneous logarithms.m#38"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 3.5 #39 -/
def rule13 : CRule where
  id := "integration.rubi_3_5_r39"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "g" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))))))
  result := (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "g" (.args [(.var "x")])))))))]
  substs := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))]
  independent := ["d", "e", "n", "a", "b"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203731
  description := "RUBI 3.5 #39"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:39" "3 Logarithms/3.5 Miscellaneous logarithms.m#39"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #25 -/
def rule32 : CRule where
  id := "integration.rubi_3_5_r25"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:25"
  shape := .antiderivRec; x := "x"
  body := (.app1 .ln (.fn "u" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])]
  priority := 203750
  description := "RUBI 3.5 #25"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:25" "3 Logarithms/3.5 Miscellaneous logarithms.m#25"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 3.5 #26 -/
def rule33 : CRule where
  id := "integration.rubi_3_5_r26"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  priority := 203751
  description := "RUBI 3.5 #26"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26" "3 Logarithms/3.5 Miscellaneous logarithms.m#26"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- Rubi 4.17.3.0 3.5 #38 -/
def rule38 : CRule where
  id := "integration.release4173_3_5_r38"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:38"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])]
  priority := 203756
  description := "Rubi 4.17.3.0 3.5 #38"
  provenance := release "3 Logarithms/3.5 Miscellaneous logarithms.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 3.5 #44 -/
def rule43 : CRule where
  id := "integration.rubi_3_5_r44"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:44"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.app1 .ln (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "f" (.args [(.var "x")])))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203760
  description := "RUBI 3.5 #44"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:44" "3 Logarithms/3.5 Miscellaneous logarithms.m#44"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #42 -/
def listRule42 : CRule where
  id := "integration.rubi_3_5_r42"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])]
  priority := 203764
  description := "RUBI 3.5 #42"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:42" "3 Logarithms/3.5 Miscellaneous logarithms.m#42"

/-- The heads `listRule42` uses, with their registered meanings. -/
noncomputable def listRule42.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

end

end OSR.Rubi.S3_5
