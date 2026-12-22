module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.5 Miscellaneous logarithms: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.5 #13 -/
def rule20 : CRule where
  id := "integration.rubi_3_5_r13"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.int 2))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.int 2)))))))]
  independent := ["d", "e", "f", "u0", "u1", "u2"]
  conditions := [.ne (.var "u2") (.int 0),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 0))]
  priority := 203738
  description := "RUBI 3.5 #13"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:13" "3 Logarithms/3.5 Miscellaneous logarithms.m#13"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #24 -/
def rule31 : CRule where
  id := "integration.rubi_3_5_r24"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:24"
  shape := .antiderivRec; x := "x"
  body := (.app1 .ln (.fn "u" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  priority := 203749
  description := "RUBI 3.5 #24"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:24" "3 Logarithms/3.5 Miscellaneous logarithms.m#24"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 3.5 #27 -/
def rule34 : CRule where
  id := "integration.rubi_3_5_r27"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["a", "b", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 203752
  description := "RUBI 3.5 #27"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:27" "3 Logarithms/3.5 Miscellaneous logarithms.m#27"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 3.5 #40 -/
def rule35 : CRule where
  id := "integration.rubi_3_5_r40"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:40"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["Qx0", "Qx1", "Qx2"]
  conditions := [.ne (.var "Qx2") (.int 0),
    .or (.ne (.var "Qx0") (.int 0)) (.ne (.var "Qx1") (.int 0))]
  priority := 203753
  description := "RUBI 3.5 #40"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:40" "3 Logarithms/3.5 Miscellaneous logarithms.m#40"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 3.5 #28 -/
def rule36 : CRule where
  id := "integration.rubi_3_5_r28"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .mul (.var "a") (.var "x"))) (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .mul (.var "a") (.var "x"))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))))]
  independent := ["a"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 203754
  description := "RUBI 3.5 #28"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:28" "3 Logarithms/3.5 Miscellaneous logarithms.m#28"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 3.5 #37 -/
def rule37 : CRule where
  id := "integration.release4173_3_5_r37"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:37"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  priority := 203755
  description := "Rubi 4.17.3.0 3.5 #37"
  provenance := release "3 Logarithms/3.5 Miscellaneous logarithms.m#37"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 3.5 #29 -/
def rule39 : CRule where
  id := "integration.rubi_3_5_r29"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I1"))) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 203757
  description := "RUBI 3.5 #29"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:29" "3 Logarithms/3.5 Miscellaneous logarithms.m#29"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 3.5 #40 -/
def rule40 : CRule where
  id := "integration.release4173_3_5_r40"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:40"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2"))) (.app2 .mul (.int (-1)) (.var "I3")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 203758
  description := "Rubi 4.17.3.0 3.5 #40"
  provenance := release "3 Logarithms/3.5 Miscellaneous logarithms.m#40"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 3.5 #41 -/
def listRule41 : CRule where
  id := "integration.rubi_3_5_r41"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:41"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  priority := 203763
  description := "RUBI 3.5 #41"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:41" "3 Logarithms/3.5 Miscellaneous logarithms.m#41"

/-- The heads `listRule41` uses, with their registered meanings. -/
noncomputable def listRule41.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 3.5 #43 -/
def listRule43 : CRule where
  id := "integration.rubi_3_5_r43"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:43"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2"))) (.app2 .mul (.int (-1)) (.var "I3")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 203765
  description := "RUBI 3.5 #43"
  provenance := migratedList "rubi:3 Logarithms/3.5 Miscellaneous logarithms:43" "3 Logarithms/3.5 Miscellaneous logarithms.m#43"

/-- The heads `listRule43` uses, with their registered meanings. -/
noncomputable def listRule43.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S3_5
