module

public import OSR.HeadSemantics
public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.5 Hyperbolic integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.5 #1 -/
def rule1 : CRule where
  id := "integration.rubi_8_5_r1"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207958
  description := "RUBI 8.5 #1"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:1" "8 Special functions/8.5 Hyperbolic integral functions.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #2 -/
def rule2 : CRule where
  id := "integration.rubi_8_5_r2"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207959
  description := "RUBI 8.5 #2"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:2" "8 Special functions/8.5 Hyperbolic integral functions.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #5 -/
def rule5 : CRule where
  id := "integration.rubi_8_5_r5"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 207962
  description := "RUBI 8.5 #5"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:5" "8 Special functions/8.5 Hyperbolic integral functions.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #6 -/
def rule6 : CRule where
  id := "integration.rubi_8_5_r6"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207963
  description := "RUBI 8.5 #6"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:6" "8 Special functions/8.5 Hyperbolic integral functions.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #7 -/
def rule7 : CRule where
  id := "integration.rubi_8_5_r7"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207964
  description := "RUBI 8.5 #7"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:7" "8 Special functions/8.5 Hyperbolic integral functions.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #8 -/
def rule8 : CRule where
  id := "integration.rubi_8_5_r8"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207965
  description := "RUBI 8.5 #8"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:8" "8 Special functions/8.5 Hyperbolic integral functions.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #9 -/
def rule9 : CRule where
  id := "integration.rubi_8_5_r9"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207966
  description := "RUBI 8.5 #9"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:9" "8 Special functions/8.5 Hyperbolic integral functions.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #10 -/
def rule10 : CRule where
  id := "integration.rubi_8_5_r10"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207967
  description := "RUBI 8.5 #10"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:10" "8 Special functions/8.5 Hyperbolic integral functions.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #11 -/
def rule11 : CRule where
  id := "integration.rubi_8_5_r11"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207968
  description := "RUBI 8.5 #11"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:11" "8 Special functions/8.5 Hyperbolic integral functions.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #12 -/
def rule12 : CRule where
  id := "integration.rubi_8_5_r12"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207969
  description := "RUBI 8.5 #12"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:12" "8 Special functions/8.5 Hyperbolic integral functions.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #13 -/
def rule15 : CRule where
  id := "integration.rubi_8_5_r13"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207970
  description := "RUBI 8.5 #13"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:13" "8 Special functions/8.5 Hyperbolic integral functions.m#13"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #14 -/
def rule16 : CRule where
  id := "integration.rubi_8_5_r14"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207971
  description := "RUBI 8.5 #14"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:14" "8 Special functions/8.5 Hyperbolic integral functions.m#14"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #15 -/
def rule17 : CRule where
  id := "integration.rubi_8_5_r15"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207972
  description := "RUBI 8.5 #15"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:15" "8 Special functions/8.5 Hyperbolic integral functions.m#15"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #16 -/
def rule18 : CRule where
  id := "integration.rubi_8_5_r16"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207973
  description := "RUBI 8.5 #16"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:16" "8 Special functions/8.5 Hyperbolic integral functions.m#16"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #17 -/
def rule19 : CRule where
  id := "integration.rubi_8_5_r17"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207974
  description := "RUBI 8.5 #17"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:17" "8 Special functions/8.5 Hyperbolic integral functions.m#17"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #18 -/
def rule20 : CRule where
  id := "integration.rubi_8_5_r18"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207975
  description := "RUBI 8.5 #18"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:18" "8 Special functions/8.5 Hyperbolic integral functions.m#18"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #19 -/
def rule21 : CRule where
  id := "integration.rubi_8_5_r19"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207976
  description := "RUBI 8.5 #19"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:19" "8 Special functions/8.5 Hyperbolic integral functions.m#19"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #20 -/
def rule22 : CRule where
  id := "integration.rubi_8_5_r20"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207977
  description := "RUBI 8.5 #20"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:20" "8 Special functions/8.5 Hyperbolic integral functions.m#20"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #21 -/
def rule23 : CRule where
  id := "integration.rubi_8_5_r21"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207978
  description := "RUBI 8.5 #21"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:21" "8 Special functions/8.5 Hyperbolic integral functions.m#21"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #22 -/
def rule24 : CRule where
  id := "integration.rubi_8_5_r22"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207979
  description := "RUBI 8.5 #22"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:22" "8 Special functions/8.5 Hyperbolic integral functions.m#22"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #23 -/
def rule25 : CRule where
  id := "integration.rubi_8_5_r23"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207980
  description := "RUBI 8.5 #23"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:23" "8 Special functions/8.5 Hyperbolic integral functions.m#23"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #24 -/
def rule26 : CRule where
  id := "integration.rubi_8_5_r24"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207981
  description := "RUBI 8.5 #24"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:24" "8 Special functions/8.5 Hyperbolic integral functions.m#24"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #25 -/
def rule27 : CRule where
  id := "integration.rubi_8_5_r25"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:25"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207982
  description := "RUBI 8.5 #25"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:25" "8 Special functions/8.5 Hyperbolic integral functions.m#25"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #26 -/
def rule28 : CRule where
  id := "integration.rubi_8_5_r26"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:26"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207983
  description := "RUBI 8.5 #26"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:26" "8 Special functions/8.5 Hyperbolic integral functions.m#26"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #28 -/
def rule30 : CRule where
  id := "integration.rubi_8_5_r28"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207985
  description := "RUBI 8.5 #28"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:28" "8 Special functions/8.5 Hyperbolic integral functions.m#28"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #29 -/
def rule31 : CRule where
  id := "integration.rubi_8_5_r29"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207986
  description := "RUBI 8.5 #29"
  provenance := migrated "rubi:8 Special functions/8.5 Hyperbolic integral functions:29" "8 Special functions/8.5 Hyperbolic integral functions.m#29"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

end

end OSR.Rubi.S8_5
