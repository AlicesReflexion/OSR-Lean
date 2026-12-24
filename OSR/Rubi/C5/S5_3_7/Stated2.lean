module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.7 Miscellaneous inverse tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_3_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.3.7 #3 -/
def rule3 : CRule where
  id := "integration.rubi_5_3_7_r3"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))]
  priority := 206445
  description := "RUBI 5.3.7 #3"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:3" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #4 -/
def rule4 : CRule where
  id := "integration.rubi_5_3_7_r4"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  priority := 206446
  description := "RUBI 5.3.7 #4"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:4" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #7 -/
def rule7 : CRule where
  id := "integration.rubi_5_3_7_r7"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:7"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))),
    ("I2", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "f", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 1)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  priority := 206449
  description := "RUBI 5.3.7 #7"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:7" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #8 -/
def rule8 : CRule where
  id := "integration.rubi_5_3_7_r8"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:8"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))))),
    ("I2", (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))))]
  independent := ["a", "b", "f", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 1)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  priority := 206450
  description := "RUBI 5.3.7 #8"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:8" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #9 -/
def rule9 : CRule where
  id := "integration.rubi_5_3_7_r9"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))))]
  independent := ["m", "a", "b", "f", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 1)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  priority := 206451
  description := "RUBI 5.3.7 #9"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:9" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #10 -/
def rule10 : CRule where
  id := "integration.rubi_5_3_7_r10"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))))))]
  independent := ["m", "a", "b", "f", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 1)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  priority := 206452
  description := "RUBI 5.3.7 #10"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:10" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #27 -/
def rule29 : CRule where
  id := "integration.rubi_5_3_7_r27"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:27"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206471
  description := "RUBI 5.3.7 #27"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:27" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#27"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #28 -/
def rule30 : CRule where
  id := "integration.rubi_5_3_7_r28"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:28"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206472
  description := "RUBI 5.3.7 #28"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:28" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#28"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #29 -/
def rule31 : CRule where
  id := "integration.rubi_5_3_7_r29"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:29"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206473
  description := "RUBI 5.3.7 #29"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:29" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#29"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #30 -/
def rule32 : CRule where
  id := "integration.rubi_5_3_7_r30"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:30"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206474
  description := "RUBI 5.3.7 #30"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:30" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#30"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #31 -/
def rule33 : CRule where
  id := "integration.rubi_5_3_7_r31"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:31"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d"))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206475
  description := "RUBI 5.3.7 #31"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:31" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#31"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #32 -/
def rule34 : CRule where
  id := "integration.rubi_5_3_7_r32"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:32"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d"))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206476
  description := "RUBI 5.3.7 #32"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:32" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#32"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #33 -/
def rule35 : CRule where
  id := "integration.rubi_5_3_7_r33"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:33"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206477
  description := "RUBI 5.3.7 #33"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:33" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#33"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #34 -/
def rule36 : CRule where
  id := "integration.rubi_5_3_7_r34"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:34"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206478
  description := "RUBI 5.3.7 #34"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:34" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#34"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #35 -/
def rule37 : CRule where
  id := "integration.rubi_5_3_7_r35"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206479
  description := "RUBI 5.3.7 #35"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:35" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#35"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #36 -/
def rule38 : CRule where
  id := "integration.rubi_5_3_7_r36"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206480
  description := "RUBI 5.3.7 #36"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:36" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#36"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #37 -/
def rule39 : CRule where
  id := "integration.rubi_5_3_7_r37"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206481
  description := "RUBI 5.3.7 #37"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:37" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#37"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #38 -/
def rule40 : CRule where
  id := "integration.rubi_5_3_7_r38"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206482
  description := "RUBI 5.3.7 #38"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:38" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#38"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #39 -/
def rule41 : CRule where
  id := "integration.rubi_5_3_7_r39"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206483
  description := "RUBI 5.3.7 #39"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:39" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#39"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #40 -/
def rule42 : CRule where
  id := "integration.rubi_5_3_7_r40"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206484
  description := "RUBI 5.3.7 #40"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:40" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#40"

/-- The heads `rule42` uses, with their registered meanings. -/
noncomputable def rule42.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #41 -/
def rule43 : CRule where
  id := "integration.rubi_5_3_7_r41"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206485
  description := "RUBI 5.3.7 #41"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:41" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#41"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #42 -/
def rule44 : CRule where
  id := "integration.rubi_5_3_7_r42"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c"))) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206486
  description := "RUBI 5.3.7 #42"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:42" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#42"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #55 -/
def rule57 : CRule where
  id := "integration.rubi_5_3_7_r55"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:55"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206499
  description := "RUBI 5.3.7 #55"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:55" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#55"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #56 -/
def rule58 : CRule where
  id := "integration.rubi_5_3_7_r56"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:56"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206500
  description := "RUBI 5.3.7 #56"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:56" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#56"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #57 -/
def rule59 : CRule where
  id := "integration.rubi_5_3_7_r57"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:57"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206501
  description := "RUBI 5.3.7 #57"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:57" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#57"

/-- The heads `rule59` uses, with their registered meanings. -/
noncomputable def rule59.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #58 -/
def rule60 : CRule where
  id := "integration.rubi_5_3_7_r58"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:58"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206502
  description := "RUBI 5.3.7 #58"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:58" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#58"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #63 -/
def rule65 : CRule where
  id := "integration.rubi_5_3_7_r63"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206507
  description := "RUBI 5.3.7 #63"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:63" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#63"

/-- The heads `rule65` uses, with their registered meanings. -/
noncomputable def rule65.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #64 -/
def rule66 : CRule where
  id := "integration.rubi_5_3_7_r64"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206508
  description := "RUBI 5.3.7 #64"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:64" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#64"

/-- The heads `rule66` uses, with their registered meanings. -/
noncomputable def rule66.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #65 -/
def rule67 : CRule where
  id := "integration.rubi_5_3_7_r65"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int 2)))]
  priority := 206509
  description := "RUBI 5.3.7 #65"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:65" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#65"

/-- The heads `rule67` uses, with their registered meanings. -/
noncomputable def rule67.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #66 -/
def rule68 : CRule where
  id := "integration.rubi_5_3_7_r66"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))) (.int 2)))]
  priority := 206510
  description := "RUBI 5.3.7 #66"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:66" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#66"

/-- The heads `rule68` uses, with their registered meanings. -/
noncomputable def rule68.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.7 #67 -/
def rule69 : CRule where
  id := "integration.rubi_5_3_7_r67"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:67"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.fn "u" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.fn "u" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))]
  priority := 206511
  description := "RUBI 5.3.7 #67"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:67" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#67"

/-- The heads `rule69` uses, with their registered meanings. -/
noncomputable def rule69.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.3.7 #68 -/
def rule70 : CRule where
  id := "integration.rubi_5_3_7_r68"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:68"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))]
  priority := 206512
  description := "RUBI 5.3.7 #68"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:68" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#68"

/-- The heads `rule70` uses, with their registered meanings. -/
noncomputable def rule70.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 5.3.7 #73 -/
def rule73 : CRule where
  id := "integration.release4173_5_3_7_r73"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:73"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206515
  description := "Rubi 4.17.3.0 5.3.7 #73"
  provenance := release "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#73"

/-- The heads `rule73` uses, with their registered meanings. -/
noncomputable def rule73.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 5.3.7 #74 -/
def rule74 : CRule where
  id := "integration.release4173_5_3_7_r74"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:74"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206516
  description := "Rubi 4.17.3.0 5.3.7 #74"
  provenance := release "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#74"

/-- The heads `rule74` uses, with their registered meanings. -/
noncomputable def rule74.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.3.7 #72 -/
def rule76 : CRule where
  id := "integration.rubi_5_3_7_r72"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I1"))) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 206518
  description := "RUBI 5.3.7 #72"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:72" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#72"

/-- The heads `rule76` uses, with their registered meanings. -/
noncomputable def rule76.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.3.7 #73 -/
def rule77 : CRule where
  id := "integration.rubi_5_3_7_r73"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 206519
  description := "RUBI 5.3.7 #73"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:73" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#73"

/-- The heads `rule77` uses, with their registered meanings. -/
noncomputable def rule77.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 5.3.7 #78 -/
def rule78 : CRule where
  id := "integration.release4173_5_3_7_r78"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:78"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2"))) (.app2 .mul (.int (-1)) (.var "I3")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 206520
  description := "Rubi 4.17.3.0 5.3.7 #78"
  provenance := release "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#78"

/-- The heads `rule78` uses, with their registered meanings. -/
noncomputable def rule78.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 5.3.7 #79 -/
def rule79 : CRule where
  id := "integration.release4173_5_3_7_r79"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:79"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.var "I1")) (.var "I2")) (.app2 .mul (.int (-1)) (.var "I3")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 206521
  description := "Rubi 4.17.3.0 5.3.7 #79"
  provenance := release "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#79"

/-- The heads `rule79` uses, with their registered meanings. -/
noncomputable def rule79.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.3.7 #76 -/
def listRule76 : CRule where
  id := "integration.rubi_5_3_7_r76"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:76"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206522
  description := "RUBI 5.3.7 #76"
  provenance := migratedList "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:76" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#76"

/-- The heads `listRule76` uses, with their registered meanings. -/
noncomputable def listRule76.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.3.7 #77 -/
def listRule77 : CRule where
  id := "integration.rubi_5_3_7_r77"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:77"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 206523
  description := "RUBI 5.3.7 #77"
  provenance := migratedList "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:77" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#77"

/-- The heads `listRule77` uses, with their registered meanings. -/
noncomputable def listRule77.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.3.7 #78 -/
def listRule78 : CRule where
  id := "integration.rubi_5_3_7_r78"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:78"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2"))) (.app2 .mul (.int (-1)) (.var "I3")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 206524
  description := "RUBI 5.3.7 #78"
  provenance := migratedList "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:78" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#78"

/-- The heads `listRule78` uses, with their registered meanings. -/
noncomputable def listRule78.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.3.7 #79 -/
def listRule79 : CRule where
  id := "integration.rubi_5_3_7_r79"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:79"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.var "I1")) (.var "I2")) (.app2 .mul (.int (-1)) (.var "I3")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .mul (.var "I1") (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  priority := 206525
  description := "RUBI 5.3.7 #79"
  provenance := migratedList "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:79" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#79"

/-- The heads `listRule79` uses, with their registered meanings. -/
noncomputable def listRule79.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S5_3_7
