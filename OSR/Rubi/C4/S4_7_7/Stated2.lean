module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.7 F^(c (a+b x)) trig(d+e x)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_7_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.7 #9 -/
def rule9 : CRule where
  id := "integration.rubi_4_7_7_r9"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))) (.pow (.pow (.app2 .add (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205684
  description := "RUBI 4.7.7 #9"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:9" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.7 #10 -/
def rule10 : CRule where
  id := "integration.rubi_4_7_7_r10"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205685
  description := "RUBI 4.7.7 #10"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:10" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.7 #11 -/
def rule11 : CRule where
  id := "integration.rubi_4_7_7_r11"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.pow (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205686
  description := "RUBI 4.7.7 #11"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:11" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.7 #12 -/
def rule12 : CRule where
  id := "integration.rubi_4_7_7_r12"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.var "n")) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205687
  description := "RUBI 4.7.7 #12"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:12" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.7 #23 -/
def rule25 : CRule where
  id := "integration.rubi_4_7_7_r23"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))) (.pow (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.pow (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205698
  description := "RUBI 4.7.7 #23"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:23" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#23"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.7 #24 -/
def rule26 : CRule where
  id := "integration.rubi_4_7_7_r24"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.var "n")) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n"))) (.pow (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.var "n")) (.int (-1)))))]
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205699
  description := "RUBI 4.7.7 #24"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:24" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#24"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- Rubi 4.17.3.0 4.7.7 #39 -/
def rule39 : CRule where
  id := "integration.release4173_4_7_7_r39"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m:39"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["f", "m", "F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205712
  description := "Rubi 4.17.3.0 4.7.7 #39"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#39"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 4.7.7 #40 -/
def rule40 : CRule where
  id := "integration.release4173_4_7_7_r40"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m:40"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["f", "m", "F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205713
  description := "Rubi 4.17.3.0 4.7.7 #40"
  provenance := release "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#40"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := []

/-- RUBI 4.7.7 #39 -/
def rule45 : CRule where
  id := "integration.rubi_4_7_7_r39"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m"))) (.pow (.app1 .cos (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.var "n")))))]
  independent := ["F", "c", "a", "b", "d", "e", "m", "f", "g", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205716
  description := "RUBI 4.7.7 #39"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:39" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#39"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := []

/-- RUBI 4.7.7 #40 -/
def rule46 : CRule where
  id := "integration.rubi_4_7_7_r40"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m"))) (.pow (.app1 .cos (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.var "n")))))]
  independent := ["p", "F", "c", "a", "b", "d", "e", "m", "f", "g", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205717
  description := "RUBI 4.7.7 #40"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:40" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#40"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := []

/-- RUBI 4.7.7 #45 -/
def listRule45 : CRule where
  id := "integration.rubi_4_7_7_r45"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:45"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["f", "m", "F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205722
  description := "RUBI 4.7.7 #45"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:45" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#45"

/-- The heads `listRule45` uses, with their registered meanings. -/
noncomputable def listRule45.heads : List OSR.HeadSem := []

/-- RUBI 4.7.7 #46 -/
def listRule46 : CRule where
  id := "integration.rubi_4_7_7_r46"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:46"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["f", "m", "F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205723
  description := "RUBI 4.7.7 #46"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:46" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#46"

/-- The heads `listRule46` uses, with their registered meanings. -/
noncomputable def listRule46.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_7_7
