module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.2 Tangent normalization rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_7_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.2 #1 -/
def rule1 : CRule where
  id := "integration.rubi_4_7_2_r1"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205462
  description := "RUBI 4.7.2 #1"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:1" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #2 -/
def rule2 : CRule where
  id := "integration.rubi_4_7_2_r2"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205463
  description := "RUBI 4.7.2 #2"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:2" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #3 -/
def rule3 : CRule where
  id := "integration.rubi_4_7_2_r3"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := []
  priority := 205464
  description := "RUBI 4.7.2 #3"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:3" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #4 -/
def rule4 : CRule where
  id := "integration.rubi_4_7_2_r4"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := []
  priority := 205465
  description := "RUBI 4.7.2 #4"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:4" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #5 -/
def rule5 : CRule where
  id := "integration.rubi_4_7_2_r5"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "a", "b", "n", "A", "B"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205466
  description := "RUBI 4.7.2 #5"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:5" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #6 -/
def rule6 : CRule where
  id := "integration.rubi_4_7_2_r6"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "a", "b", "n", "A", "B"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205467
  description := "RUBI 4.7.2 #6"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #7 -/
def rule7 : CRule where
  id := "integration.rubi_4_7_2_r7"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205468
  description := "RUBI 4.7.2 #7"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:7" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #8 -/
def rule8 : CRule where
  id := "integration.rubi_4_7_2_r8"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205469
  description := "RUBI 4.7.2 #8"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:8" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #9 -/
def rule9 : CRule where
  id := "integration.rubi_4_7_2_r9"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "B", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205470
  description := "RUBI 4.7.2 #9"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:9" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #10 -/
def rule10 : CRule where
  id := "integration.rubi_4_7_2_r10"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "B", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205471
  description := "RUBI 4.7.2 #10"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:10" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #11 -/
def rule11 : CRule where
  id := "integration.rubi_4_7_2_r11"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205472
  description := "RUBI 4.7.2 #11"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:11" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #12 -/
def rule12 : CRule where
  id := "integration.rubi_4_7_2_r12"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205473
  description := "RUBI 4.7.2 #12"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:12" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #13 -/
def rule13 : CRule where
  id := "integration.rubi_4_7_2_r13"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205474
  description := "RUBI 4.7.2 #13"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:13" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #14 -/
def rule14 : CRule where
  id := "integration.rubi_4_7_2_r14"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205475
  description := "RUBI 4.7.2 #14"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:14" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #15 -/
def rule15 : CRule where
  id := "integration.rubi_4_7_2_r15"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "C", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205476
  description := "RUBI 4.7.2 #15"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:15" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #16 -/
def rule16 : CRule where
  id := "integration.rubi_4_7_2_r16"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "C", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205477
  description := "RUBI 4.7.2 #16"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:16" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #17 -/
def rule17 : CRule where
  id := "integration.rubi_4_7_2_r17"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "A") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "B") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205478
  description := "RUBI 4.7.2 #17"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:17" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #18 -/
def rule18 : CRule where
  id := "integration.rubi_4_7_2_r18"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .mul (.var "B") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n1")))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n2")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["A", "a", "b", "n", "B", "n1", "C", "n2"]
  conditions := [.eq (.var "n1") (.app2 .add (.var "n") (.int 1)),
    .eq (.var "n2") (.app2 .add (.var "n") (.int 2)),
    .ne (.var "A") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n1") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "n2") (.int 0)]
  priority := 205479
  description := "RUBI 4.7.2 #18"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:18" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

/-- RUBI 4.7.2 #19 -/
def rule19 : CRule where
  id := "integration.rubi_4_7_2_r19"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .mul (.var "B") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n1")))) (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n2")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["A", "a", "b", "n", "B", "n1", "C", "n2"]
  conditions := [.eq (.var "n1") (.app2 .add (.var "n") (.int 1)),
    .eq (.var "n2") (.app2 .add (.var "n") (.int 2)),
    .ne (.var "A") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n1") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "n2") (.int 0)]
  priority := 205480
  description := "RUBI 4.7.2 #19"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:19" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_7_2
