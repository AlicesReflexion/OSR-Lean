module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.1: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi.S4_7_1

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.1 #1, off a branch cut -/
def rule1_offCut : CRule where
  id := "integration.rubi_4_7_1_r1_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205436
  description := "RUBI 4.7.1 #1, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:1" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#1"

/-- The heads `rule1_offCut` uses, with their registered meanings. -/
noncomputable def rule1_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.7.1 #2, off a branch cut -/
def rule2_offCut : CRule where
  id := "integration.rubi_4_7_1_r2_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205437
  description := "RUBI 4.7.1 #2, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:2" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#2"

/-- The heads `rule2_offCut` uses, with their registered meanings. -/
noncomputable def rule2_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.7.1 #3, off a branch cut -/
def rule3_offCut : CRule where
  id := "integration.rubi_4_7_1_r3_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205438
  description := "RUBI 4.7.1 #3, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:3" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#3"

/-- The heads `rule3_offCut` uses, with their registered meanings. -/
noncomputable def rule3_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.7.1 #4, off a branch cut -/
def rule4_offCut : CRule where
  id := "integration.rubi_4_7_1_r4_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205439
  description := "RUBI 4.7.1 #4, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:4" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#4"

/-- The heads `rule4_offCut` uses, with their registered meanings. -/
noncomputable def rule4_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.7.1 #5, off a branch cut -/
def rule5_offCut : CRule where
  id := "integration.rubi_4_7_1_r5_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205440
  description := "RUBI 4.7.1 #5, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:5" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#5"

/-- The heads `rule5_offCut` uses, with their registered meanings. -/
noncomputable def rule5_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.7.1 #9, off a branch cut -/
def rule9_offCut : CRule where
  id := "integration.rubi_4_7_1_r9_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205444
  description := "RUBI 4.7.1 #9, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:9" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#9"

/-- The heads `rule9_offCut` uses, with their registered meanings. -/
noncomputable def rule9_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.7.1 #10, off a branch cut -/
def rule10_offCut : CRule where
  id := "integration.rubi_4_7_1_r10_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205445
  description := "RUBI 4.7.1 #10, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:10" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#10"

/-- The heads `rule10_offCut` uses, with their registered meanings. -/
noncomputable def rule10_offCut.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_7_1
