module

public import OSR.HeadSemantics
public import OSR.Heads.Erf
public import OSR.Heads.Erfc
public import OSR.Heads.Erfi
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.1 Error functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.1 #1 -/
def rule1 : CRule where
  id := "integration.rubi_8_1_r1"; legacyId := some "rubi:8 Special functions/8.1 Error functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207779
  description := "RUBI 8.1 #1"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:1" "8 Special functions/8.1 Error functions.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #2 -/
def rule2 : CRule where
  id := "integration.rubi_8_1_r2"; legacyId := some "rubi:8 Special functions/8.1 Error functions:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207780
  description := "RUBI 8.1 #2"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:2" "8 Special functions/8.1 Error functions.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #3 -/
def rule3 : CRule where
  id := "integration.rubi_8_1_r3"; legacyId := some "rubi:8 Special functions/8.1 Error functions:3"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207781
  description := "RUBI 8.1 #3"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:3" "8 Special functions/8.1 Error functions.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #4 -/
def rule4 : CRule where
  id := "integration.rubi_8_1_r4"; legacyId := some "rubi:8 Special functions/8.1 Error functions:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207782
  description := "RUBI 8.1 #4"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:4" "8 Special functions/8.1 Error functions.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #5 -/
def rule5 : CRule where
  id := "integration.rubi_8_1_r5"; legacyId := some "rubi:8 Special functions/8.1 Error functions:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207783
  description := "RUBI 8.1 #5"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:5" "8 Special functions/8.1 Error functions.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #6 -/
def rule6 : CRule where
  id := "integration.rubi_8_1_r6"; legacyId := some "rubi:8 Special functions/8.1 Error functions:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207784
  description := "RUBI 8.1 #6"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:6" "8 Special functions/8.1 Error functions.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #7 -/
def rule7 : CRule where
  id := "integration.rubi_8_1_r7"; legacyId := some "rubi:8 Special functions/8.1 Error functions:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207785
  description := "RUBI 8.1 #7"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:7" "8 Special functions/8.1 Error functions.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #8 -/
def rule8 : CRule where
  id := "integration.rubi_8_1_r8"; legacyId := some "rubi:8 Special functions/8.1 Error functions:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207786
  description := "RUBI 8.1 #8"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:8" "8 Special functions/8.1 Error functions.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #9 -/
def rule9 : CRule where
  id := "integration.rubi_8_1_r9"; legacyId := some "rubi:8 Special functions/8.1 Error functions:9"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207787
  description := "RUBI 8.1 #9"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:9" "8 Special functions/8.1 Error functions.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #11 -/
def rule11 : CRule where
  id := "integration.rubi_8_1_r11"; legacyId := some "rubi:8 Special functions/8.1 Error functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app1 .ln (.var "x")) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutReal := [(.var "x")]
  offCutComplex := [(.var "x")]
  priority := 207789
  description := "RUBI 8.1 #11"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:11" "8 Special functions/8.1 Error functions.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfc]

/-- RUBI 8.1 #13 -/
def rule13 : CRule where
  id := "integration.rubi_8_1_r13"; legacyId := some "rubi:8 Special functions/8.1 Error functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207791
  description := "RUBI 8.1 #13"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:13" "8 Special functions/8.1 Error functions.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #14 -/
def rule14 : CRule where
  id := "integration.rubi_8_1_r14"; legacyId := some "rubi:8 Special functions/8.1 Error functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207792
  description := "RUBI 8.1 #14"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:14" "8 Special functions/8.1 Error functions.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #15 -/
def rule15 : CRule where
  id := "integration.rubi_8_1_r15"; legacyId := some "rubi:8 Special functions/8.1 Error functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207793
  description := "RUBI 8.1 #15"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:15" "8 Special functions/8.1 Error functions.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #16 -/
def rule16 : CRule where
  id := "integration.rubi_8_1_r16"; legacyId := some "rubi:8 Special functions/8.1 Error functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.or (.int (.var "m")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207794
  description := "RUBI 8.1 #16"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:16" "8 Special functions/8.1 Error functions.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #17 -/
def rule17 : CRule where
  id := "integration.rubi_8_1_r17"; legacyId := some "rubi:8 Special functions/8.1 Error functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "b")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.or (.int (.var "m")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207795
  description := "RUBI 8.1 #17"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:17" "8 Special functions/8.1 Error functions.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #18 -/
def rule18 : CRule where
  id := "integration.rubi_8_1_r18"; legacyId := some "rubi:8 Special functions/8.1 Error functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.or (.int (.var "m")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207796
  description := "RUBI 8.1 #18"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:18" "8 Special functions/8.1 Error functions.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #19 -/
def rule19 : CRule where
  id := "integration.rubi_8_1_r19"; legacyId := some "rubi:8 Special functions/8.1 Error functions:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207797
  description := "RUBI 8.1 #19"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:19" "8 Special functions/8.1 Error functions.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #20 -/
def rule20 : CRule where
  id := "integration.rubi_8_1_r20"; legacyId := some "rubi:8 Special functions/8.1 Error functions:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207798
  description := "RUBI 8.1 #20"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:20" "8 Special functions/8.1 Error functions.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #21 -/
def rule21 : CRule where
  id := "integration.rubi_8_1_r21"; legacyId := some "rubi:8 Special functions/8.1 Error functions:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207799
  description := "RUBI 8.1 #21"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:21" "8 Special functions/8.1 Error functions.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #22 -/
def rule22 : CRule where
  id := "integration.rubi_8_1_r22"; legacyId := some "rubi:8 Special functions/8.1 Error functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207800
  description := "RUBI 8.1 #22"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:22" "8 Special functions/8.1 Error functions.m#22"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #23 -/
def rule23 : CRule where
  id := "integration.rubi_8_1_r23"; legacyId := some "rubi:8 Special functions/8.1 Error functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207801
  description := "RUBI 8.1 #23"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:23" "8 Special functions/8.1 Error functions.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #24 -/
def rule24 : CRule where
  id := "integration.rubi_8_1_r24"; legacyId := some "rubi:8 Special functions/8.1 Error functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207802
  description := "RUBI 8.1 #24"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:24" "8 Special functions/8.1 Error functions.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #25 -/
def rule25 : CRule where
  id := "integration.rubi_8_1_r25"; legacyId := some "rubi:8 Special functions/8.1 Error functions:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.var "c")) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207803
  description := "RUBI 8.1 #25"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:25" "8 Special functions/8.1 Error functions.m#25"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #26 -/
def rule26 : CRule where
  id := "integration.rubi_8_1_r26"; legacyId := some "rubi:8 Special functions/8.1 Error functions:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.var "c"))) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207804
  description := "RUBI 8.1 #26"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:26" "8 Special functions/8.1 Error functions.m#26"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #27 -/
def rule27 : CRule where
  id := "integration.rubi_8_1_r27"; legacyId := some "rubi:8 Special functions/8.1 Error functions:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.var "c")) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207805
  description := "RUBI 8.1 #27"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:27" "8 Special functions/8.1 Error functions.m#27"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #29 -/
def rule29 : CRule where
  id := "integration.rubi_8_1_r29"; legacyId := some "rubi:8 Special functions/8.1 Error functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207807
  description := "RUBI 8.1 #29"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:29" "8 Special functions/8.1 Error functions.m#29"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfc]

/-- RUBI 8.1 #31 -/
def rule31 : CRule where
  id := "integration.rubi_8_1_r31"; legacyId := some "rubi:8 Special functions/8.1 Error functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207809
  description := "RUBI 8.1 #31"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:31" "8 Special functions/8.1 Error functions.m#31"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #32 -/
def rule32 : CRule where
  id := "integration.rubi_8_1_r32"; legacyId := some "rubi:8 Special functions/8.1 Error functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207810
  description := "RUBI 8.1 #32"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:32" "8 Special functions/8.1 Error functions.m#32"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #33 -/
def rule33 : CRule where
  id := "integration.rubi_8_1_r33"; legacyId := some "rubi:8 Special functions/8.1 Error functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207811
  description := "RUBI 8.1 #33"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:33" "8 Special functions/8.1 Error functions.m#33"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #34 -/
def rule34 : CRule where
  id := "integration.rubi_8_1_r34"; legacyId := some "rubi:8 Special functions/8.1 Error functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207812
  description := "RUBI 8.1 #34"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:34" "8 Special functions/8.1 Error functions.m#34"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #35 -/
def rule35 : CRule where
  id := "integration.rubi_8_1_r35"; legacyId := some "rubi:8 Special functions/8.1 Error functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207813
  description := "RUBI 8.1 #35"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:35" "8 Special functions/8.1 Error functions.m#35"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #36 -/
def rule36 : CRule where
  id := "integration.rubi_8_1_r36"; legacyId := some "rubi:8 Special functions/8.1 Error functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207814
  description := "RUBI 8.1 #36"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:36" "8 Special functions/8.1 Error functions.m#36"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #37 -/
def rule37 : CRule where
  id := "integration.rubi_8_1_r37"; legacyId := some "rubi:8 Special functions/8.1 Error functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207815
  description := "RUBI 8.1 #37"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:37" "8 Special functions/8.1 Error functions.m#37"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #38 -/
def rule38 : CRule where
  id := "integration.rubi_8_1_r38"; legacyId := some "rubi:8 Special functions/8.1 Error functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207816
  description := "RUBI 8.1 #38"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:38" "8 Special functions/8.1 Error functions.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #39 -/
def rule39 : CRule where
  id := "integration.rubi_8_1_r39"; legacyId := some "rubi:8 Special functions/8.1 Error functions:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207817
  description := "RUBI 8.1 #39"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:39" "8 Special functions/8.1 Error functions.m#39"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #41 -/
def rule41 : CRule where
  id := "integration.rubi_8_1_r41"; legacyId := some "rubi:8 Special functions/8.1 Error functions:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207819
  description := "RUBI 8.1 #41"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:41" "8 Special functions/8.1 Error functions.m#41"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfc]

/-- RUBI 8.1 #43 -/
def rule43 : CRule where
  id := "integration.rubi_8_1_r43"; legacyId := some "rubi:8 Special functions/8.1 Error functions:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207821
  description := "RUBI 8.1 #43"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:43" "8 Special functions/8.1 Error functions.m#43"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #44 -/
def rule44 : CRule where
  id := "integration.rubi_8_1_r44"; legacyId := some "rubi:8 Special functions/8.1 Error functions:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207822
  description := "RUBI 8.1 #44"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:44" "8 Special functions/8.1 Error functions.m#44"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #45 -/
def rule45 : CRule where
  id := "integration.rubi_8_1_r45"; legacyId := some "rubi:8 Special functions/8.1 Error functions:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207823
  description := "RUBI 8.1 #45"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:45" "8 Special functions/8.1 Error functions.m#45"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #46 -/
def rule46 : CRule where
  id := "integration.rubi_8_1_r46"; legacyId := some "rubi:8 Special functions/8.1 Error functions:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207824
  description := "RUBI 8.1 #46"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:46" "8 Special functions/8.1 Error functions.m#46"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #47 -/
def rule47 : CRule where
  id := "integration.rubi_8_1_r47"; legacyId := some "rubi:8 Special functions/8.1 Error functions:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207825
  description := "RUBI 8.1 #47"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:47" "8 Special functions/8.1 Error functions.m#47"

/-- The heads `rule47` uses, with their registered meanings. -/
noncomputable def rule47.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #48 -/
def rule48 : CRule where
  id := "integration.rubi_8_1_r48"; legacyId := some "rubi:8 Special functions/8.1 Error functions:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207826
  description := "RUBI 8.1 #48"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:48" "8 Special functions/8.1 Error functions.m#48"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #49 -/
def rule49 : CRule where
  id := "integration.rubi_8_1_r49"; legacyId := some "rubi:8 Special functions/8.1 Error functions:49"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207827
  description := "RUBI 8.1 #49"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:49" "8 Special functions/8.1 Error functions.m#49"

/-- The heads `rule49` uses, with their registered meanings. -/
noncomputable def rule49.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #50 -/
def rule50 : CRule where
  id := "integration.rubi_8_1_r50"; legacyId := some "rubi:8 Special functions/8.1 Error functions:50"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207828
  description := "RUBI 8.1 #50"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:50" "8 Special functions/8.1 Error functions.m#50"

/-- The heads `rule50` uses, with their registered meanings. -/
noncomputable def rule50.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #51 -/
def rule51 : CRule where
  id := "integration.rubi_8_1_r51"; legacyId := some "rubi:8 Special functions/8.1 Error functions:51"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .root (.const .pi) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207829
  description := "RUBI 8.1 #51"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:51" "8 Special functions/8.1 Error functions.m#51"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #53 -/
def rule53 : CRule where
  id := "integration.rubi_8_1_r53"; legacyId := some "rubi:8 Special functions/8.1 Error functions:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207831
  description := "RUBI 8.1 #53"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:53" "8 Special functions/8.1 Error functions.m#53"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #54 -/
def rule54 : CRule where
  id := "integration.rubi_8_1_r54"; legacyId := some "rubi:8 Special functions/8.1 Error functions:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207832
  description := "RUBI 8.1 #54"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:54" "8 Special functions/8.1 Error functions.m#54"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #55 -/
def rule55 : CRule where
  id := "integration.rubi_8_1_r55"; legacyId := some "rubi:8 Special functions/8.1 Error functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207833
  description := "RUBI 8.1 #55"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:55" "8 Special functions/8.1 Error functions.m#55"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #56 -/
def rule56 : CRule where
  id := "integration.rubi_8_1_r56"; legacyId := some "rubi:8 Special functions/8.1 Error functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207834
  description := "RUBI 8.1 #56"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:56" "8 Special functions/8.1 Error functions.m#56"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erf]

/-- RUBI 8.1 #57 -/
def rule57 : CRule where
  id := "integration.rubi_8_1_r57"; legacyId := some "rubi:8 Special functions/8.1 Error functions:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207835
  description := "RUBI 8.1 #57"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:57" "8 Special functions/8.1 Error functions.m#57"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erfc]

/-- RUBI 8.1 #58 -/
def rule58 : CRule where
  id := "integration.rubi_8_1_r58"; legacyId := some "rubi:8 Special functions/8.1 Error functions:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207836
  description := "RUBI 8.1 #58"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:58" "8 Special functions/8.1 Error functions.m#58"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erfi]

/-- RUBI 8.1 #59 -/
def rule59 : CRule where
  id := "integration.rubi_8_1_r59"; legacyId := some "rubi:8 Special functions/8.1 Error functions:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207837
  description := "RUBI 8.1 #59"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:59" "8 Special functions/8.1 Error functions.m#59"

/-- The heads `rule59` uses, with their registered meanings. -/
noncomputable def rule59.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erf]

/-- RUBI 8.1 #60 -/
def rule60 : CRule where
  id := "integration.rubi_8_1_r60"; legacyId := some "rubi:8 Special functions/8.1 Error functions:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207838
  description := "RUBI 8.1 #60"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:60" "8 Special functions/8.1 Error functions.m#60"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erfc]

/-- RUBI 8.1 #61 -/
def rule61 : CRule where
  id := "integration.rubi_8_1_r61"; legacyId := some "rubi:8 Special functions/8.1 Error functions:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207839
  description := "RUBI 8.1 #61"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:61" "8 Special functions/8.1 Error functions.m#61"

/-- The heads `rule61` uses, with their registered meanings. -/
noncomputable def rule61.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erfi]

/-- RUBI 8.1 #62 -/
def rule62 : CRule where
  id := "integration.rubi_8_1_r62"; legacyId := some "rubi:8 Special functions/8.1 Error functions:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207840
  description := "RUBI 8.1 #62"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:62" "8 Special functions/8.1 Error functions.m#62"

/-- The heads `rule62` uses, with their registered meanings. -/
noncomputable def rule62.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #63 -/
def rule63 : CRule where
  id := "integration.rubi_8_1_r63"; legacyId := some "rubi:8 Special functions/8.1 Error functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207841
  description := "RUBI 8.1 #63"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:63" "8 Special functions/8.1 Error functions.m#63"

/-- The heads `rule63` uses, with their registered meanings. -/
noncomputable def rule63.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #64 -/
def rule64 : CRule where
  id := "integration.rubi_8_1_r64"; legacyId := some "rubi:8 Special functions/8.1 Error functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207842
  description := "RUBI 8.1 #64"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:64" "8 Special functions/8.1 Error functions.m#64"

/-- The heads `rule64` uses, with their registered meanings. -/
noncomputable def rule64.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 8.1 #65 -/
def rule65 : CRule where
  id := "integration.rubi_8_1_r65"; legacyId := some "rubi:8 Special functions/8.1 Error functions:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207843
  description := "RUBI 8.1 #65"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:65" "8 Special functions/8.1 Error functions.m#65"

/-- The heads `rule65` uses, with their registered meanings. -/
noncomputable def rule65.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 8.1 #66 -/
def rule66 : CRule where
  id := "integration.rubi_8_1_r66"; legacyId := some "rubi:8 Special functions/8.1 Error functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207844
  description := "RUBI 8.1 #66"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:66" "8 Special functions/8.1 Error functions.m#66"

/-- The heads `rule66` uses, with their registered meanings. -/
noncomputable def rule66.heads : List OSR.HeadSem := [OSR.Heads.erfc]

/-- RUBI 8.1 #67 -/
def rule67 : CRule where
  id := "integration.rubi_8_1_r67"; legacyId := some "rubi:8 Special functions/8.1 Error functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207845
  description := "RUBI 8.1 #67"
  provenance := migrated "rubi:8 Special functions/8.1 Error functions:67" "8 Special functions/8.1 Error functions.m#67"

/-- The heads `rule67` uses, with their registered meanings. -/
noncomputable def rule67.heads : List OSR.HeadSem := [OSR.Heads.erfi]

end

end OSR.Rubi.S8_1
