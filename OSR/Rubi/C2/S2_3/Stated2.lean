module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.3 Miscellaneous exponentials: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 2.3 #2 -/
def rule2 : CRule where
  id := "integration.release4173_2_3_r2"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))]
  independent := ["F", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0)]
  priority := 203312
  description := "Rubi 4.17.3.0 2.3 #2"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 2.3 #3 -/
def rule3 : CRule where
  id := "integration.release4173_2_3_r3"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.fn "Px" (.args [(.var "x")]))))]
  independent := ["F", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203313
  description := "Rubi 4.17.3.0 2.3 #3"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 2.3 #5 -/
def rule5 : CRule where
  id := "integration.release4173_2_3_r5"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))]
  independent := ["d", "e", "m", "F", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0)]
  priority := 203315
  description := "Rubi 4.17.3.0 2.3 #5"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 2.3 #6 -/
def rule6 : CRule where
  id := "integration.release4173_2_3_r6"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))))]
  independent := ["d", "e", "m", "F", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203316
  description := "Rubi 4.17.3.0 2.3 #6"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 2.3 #91 -/
def rule13 : CRule where
  id := "integration.rubi_2_3_r91"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:91"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))),
    .nint (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203323
  description := "RUBI 2.3 #91"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:91" "2 Exponentials/2.3 Miscellaneous exponentials.m#91"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 2.3 #17 -/
def rule19 : CRule where
  id := "integration.rubi_2_3_r17"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .gt (.int 5) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .nrat (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203329
  description := "RUBI 2.3 #17"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:17" "2 Exponentials/2.3 Miscellaneous exponentials.m#17"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #19 -/
def rule21 : CRule where
  id := "integration.rubi_2_3_r19"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int (-4)),
    .gt (.int 5) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .nrat (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203331
  description := "RUBI 2.3 #19"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:19" "2 Exponentials/2.3 Miscellaneous exponentials.m#19"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #29 -/
def rule33 : CRule where
  id := "integration.rubi_2_3_r29"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.fn "u" (.args [(.var "x")]))))]
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203343
  description := "RUBI 2.3 #29"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:29" "2 Exponentials/2.3 Miscellaneous exponentials.m#29"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 2.3 #34 -/
def rule34 : CRule where
  id := "integration.release4173_2_3_r34"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "v0", "v1", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0)]
  priority := 203344
  description := "Rubi 4.17.3.0 2.3 #34"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#34"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 2.3 #52 -/
def rule52 : CRule where
  id := "integration.release4173_2_3_r52"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:52"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["m", "F", "e", "c", "d", "a", "b", "p"]
  conditions := [.pred ⟨"osr1", "identity"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) (.args []),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203362
  description := "Rubi 4.17.3.0 2.3 #52"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#52"

/-- The heads `rule52` uses, with their registered meanings. -/
noncomputable def rule52.heads : List OSR.HeadSem := [OSR.Heads.identity]

/-- RUBI 2.3 #98 -/
def rule64 : CRule where
  id := "integration.rubi_2_3_r98"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:98"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))])) (.pow (.var "G") (.app2 .add (.app2 .mul (.var "f") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.var "h")) (.pow (.var "d") (.int (-1))))))) (.pow (.var "H") (.app2 .add (.app2 .mul (.var "r") (.var "t")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "s")) (.var "t")) (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Numerator"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))]))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))])) (.int (-1))))))]
  independent := ["G", "h", "f", "g", "H", "t", "r", "s", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.rat (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "t") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "H") (.int 1),
    .ne (.var "F") (.int 1)]
  priority := 203372
  description := "RUBI 2.3 #98"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:98" "2 Exponentials/2.3 Miscellaneous exponentials.m#98"

/-- The heads `rule64` uses, with their registered meanings. -/
noncomputable def rule64.heads : List OSR.HeadSem := [OSR.Heads.denominator, OSR.Heads.numerator]

/-- RUBI 2.3 #102 -/
def rule75 : CRule where
  id := "integration.rubi_2_3_r102"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:102"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["m", "a", "F", "c", "d", "b"]
  conditions := [.pred ⟨"osr1", "identity"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) (.args []),
    .gt (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203383
  description := "RUBI 2.3 #102"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:102" "2 Exponentials/2.3 Miscellaneous exponentials.m#102"

/-- The heads `rule75` uses, with their registered meanings. -/
noncomputable def rule75.heads : List OSR.HeadSem := [OSR.Heads.identity]

/-- RUBI 2.3 #64 -/
def rule79 : CRule where
  id := "integration.rubi_2_3_r64"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "F", "g", "d", "e", "n", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203387
  description := "RUBI 2.3 #64"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:64" "2 Exponentials/2.3 Miscellaneous exponentials.m#64"

/-- The heads `rule79` uses, with their registered meanings. -/
noncomputable def rule79.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 2.3 #65 -/
def rule80 : CRule where
  id := "integration.rubi_2_3_r65"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "F", "g", "d", "e", "n", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203388
  description := "RUBI 2.3 #65"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:65" "2 Exponentials/2.3 Miscellaneous exponentials.m#65"

/-- The heads `rule80` uses, with their registered meanings. -/
noncomputable def rule80.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 2.3 #106 -/
def rule107 : CRule where
  id := "integration.rubi_2_3_r106"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:106"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.fn "w" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []))])) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args []))])) (.int (-1)))) (.pow (.var "F") (.fn "u" (.args [(.var "x")])))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))))
  independent := ["F", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args [])),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.app2 .mul (.fn "w" (.args [(.var "x")])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args []))]))), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []))])))]) (.args []),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203414
  description := "RUBI 2.3 #106"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:106" "2 Exponentials/2.3 Miscellaneous exponentials.m#106"

/-- The heads `rule107` uses, with their registered meanings. -/
noncomputable def rule107.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.identity, OSR.Heads.derivative]

/-- RUBI 2.3 #2 -/
def listRule2 : CRule where
  id := "integration.rubi_2_3_r2"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))]
  independent := ["F", "c", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0)]
  priority := 203420
  description := "RUBI 2.3 #2"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:2" "2 Exponentials/2.3 Miscellaneous exponentials.m#2"

/-- The heads `listRule2` uses, with their registered meanings. -/
noncomputable def listRule2.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 2.3 #3 -/
def listRule3 : CRule where
  id := "integration.rubi_2_3_r3"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.fn "u" (.args [(.var "x")]))))]
  independent := ["F", "c", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203421
  description := "RUBI 2.3 #3"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:3" "2 Exponentials/2.3 Miscellaneous exponentials.m#3"

/-- The heads `listRule3` uses, with their registered meanings. -/
noncomputable def listRule3.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 2.3 #94 -/
def listRule94 : CRule where
  id := "integration.rubi_2_3_r94"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:94"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["m", "F", "e", "c", "d", "a", "b", "p"]
  conditions := [.pred ⟨"osr1", "identity"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) (.args []),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203430
  description := "RUBI 2.3 #94"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:94" "2 Exponentials/2.3 Miscellaneous exponentials.m#94"

/-- The heads `listRule94` uses, with their registered meanings. -/
noncomputable def listRule94.heads : List OSR.HeadSem := [OSR.Heads.identity]

end

end OSR.Rubi.S2_3
