module

public import OSR.HeadSemantics
public import OSR.Heads.Erf
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.2 Fresnel integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.2 #1 -/
def rule1 : CRule where
  id := "integration.rubi_8_2_r1"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.pow (.app2 .mul (.var "b") (.const .pi)) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207848
  description := "RUBI 8.2 #1"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:1" "8 Special functions/8.2 Fresnel integral functions.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #2 -/
def rule2 : CRule where
  id := "integration.rubi_8_2_r2"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))) (.pow (.app2 .mul (.var "b") (.const .pi)) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207849
  description := "RUBI 8.2 #2"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:2" "8 Special functions/8.2 Fresnel integral functions.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #3 -/
def rule3 : CRule where
  id := "integration.rubi_8_2_r3"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207850
  description := "RUBI 8.2 #3"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:3" "8 Special functions/8.2 Fresnel integral functions.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #4 -/
def rule4 : CRule where
  id := "integration.rubi_8_2_r4"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207851
  description := "RUBI 8.2 #4"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:4" "8 Special functions/8.2 Fresnel integral functions.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #5 -/
def rule5 : CRule where
  id := "integration.rubi_8_2_r5"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207852
  description := "RUBI 8.2 #5"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:5" "8 Special functions/8.2 Fresnel integral functions.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #6 -/
def rule6 : CRule where
  id := "integration.rubi_8_2_r6"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207853
  description := "RUBI 8.2 #6"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:6" "8 Special functions/8.2 Fresnel integral functions.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #7 -/
def rule7 : CRule where
  id := "integration.rubi_8_2_r7"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 4) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207854
  description := "RUBI 8.2 #7"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:7" "8 Special functions/8.2 Fresnel integral functions.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erf, OSR.Heads.fresnelS]

/-- RUBI 8.2 #8 -/
def rule8 : CRule where
  id := "integration.rubi_8_2_r8"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 4) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207855
  description := "RUBI 8.2 #8"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:8" "8 Special functions/8.2 Fresnel integral functions.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erf, OSR.Heads.fresnelC]

/-- RUBI 8.2 #9 -/
def rule9 : CRule where
  id := "integration.rubi_8_2_r9"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))))]
  independent := ["d", "m", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207856
  description := "RUBI 8.2 #9"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:9" "8 Special functions/8.2 Fresnel integral functions.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #10 -/
def rule10 : CRule where
  id := "integration.rubi_8_2_r10"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))))]
  independent := ["d", "m", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207857
  description := "RUBI 8.2 #10"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:10" "8 Special functions/8.2 Fresnel integral functions.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #11 -/
def rule11 : CRule where
  id := "integration.rubi_8_2_r11"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207858
  description := "RUBI 8.2 #11"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:11" "8 Special functions/8.2 Fresnel integral functions.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #12 -/
def rule12 : CRule where
  id := "integration.rubi_8_2_r12"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207859
  description := "RUBI 8.2 #12"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:12" "8 Special functions/8.2 Fresnel integral functions.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #13 -/
def rule13 : CRule where
  id := "integration.rubi_8_2_r13"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207860
  description := "RUBI 8.2 #13"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:13" "8 Special functions/8.2 Fresnel integral functions.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #14 -/
def rule14 : CRule where
  id := "integration.rubi_8_2_r14"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207861
  description := "RUBI 8.2 #14"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:14" "8 Special functions/8.2 Fresnel integral functions.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #15 -/
def rule15 : CRule where
  id := "integration.rubi_8_2_r15"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207862
  description := "RUBI 8.2 #15"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:15" "8 Special functions/8.2 Fresnel integral functions.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #16 -/
def rule16 : CRule where
  id := "integration.rubi_8_2_r16"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207863
  description := "RUBI 8.2 #16"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:16" "8 Special functions/8.2 Fresnel integral functions.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #17 -/
def rule17 : CRule where
  id := "integration.rubi_8_2_r17"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207864
  description := "RUBI 8.2 #17"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:17" "8 Special functions/8.2 Fresnel integral functions.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #18 -/
def rule18 : CRule where
  id := "integration.rubi_8_2_r18"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207865
  description := "RUBI 8.2 #18"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:18" "8 Special functions/8.2 Fresnel integral functions.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #19 -/
def rule19 : CRule where
  id := "integration.rubi_8_2_r19"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 4) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "b")) (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "b")) (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.const .pi) (.int 2))) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207866
  description := "RUBI 8.2 #19"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:19" "8 Special functions/8.2 Fresnel integral functions.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erf, OSR.Heads.fresnelS]

/-- RUBI 8.2 #20 -/
def rule20 : CRule where
  id := "integration.rubi_8_2_r20"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 4) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "b")) (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "b")) (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.const .pi) (.int 2))) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207867
  description := "RUBI 8.2 #20"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:20" "8 Special functions/8.2 Fresnel integral functions.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.erf, OSR.Heads.fresnelC]

/-- RUBI 8.2 #21 -/
def rule21 : CRule where
  id := "integration.rubi_8_2_r21"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207868
  description := "RUBI 8.2 #21"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:21" "8 Special functions/8.2 Fresnel integral functions.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #22 -/
def rule22 : CRule where
  id := "integration.rubi_8_2_r22"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207869
  description := "RUBI 8.2 #22"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:22" "8 Special functions/8.2 Fresnel integral functions.m#22"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #23 -/
def rule23 : CRule where
  id := "integration.rubi_8_2_r23"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["d", "b", "n"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207870
  description := "RUBI 8.2 #23"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:23" "8 Special functions/8.2 Fresnel integral functions.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #24 -/
def rule24 : CRule where
  id := "integration.rubi_8_2_r24"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["d", "b", "n"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207871
  description := "RUBI 8.2 #24"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:24" "8 Special functions/8.2 Fresnel integral functions.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #24 for `d = π b^2/2`. -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_8_2_r24_nondegenerate"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["d", "b", "n"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .eq (.var "d") (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2)))]
  priority := 207871
  description := "RUBI 8.2 #24"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:24" "8 Special functions/8.2 Fresnel integral functions.m#24"

/-- The heads `rule24_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule24_nondegenerate.heads : List OSR.HeadSem := rule24.heads

/-- RUBI 8.2 #25 -/
def rule25 : CRule where
  id := "integration.rubi_8_2_r25"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.var "c")) (.var "I1")) (.app2 .mul (.app1 .cos (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207872
  description := "RUBI 8.2 #25"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:25" "8 Special functions/8.2 Fresnel integral functions.m#25"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #26 -/
def rule26 : CRule where
  id := "integration.rubi_8_2_r26"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "c")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "c"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207873
  description := "RUBI 8.2 #26"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:26" "8 Special functions/8.2 Fresnel integral functions.m#26"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #27 -/
def rule27 : CRule where
  id := "integration.rubi_8_2_r27"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207874
  description := "RUBI 8.2 #27"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:27" "8 Special functions/8.2 Fresnel integral functions.m#27"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #28 -/
def rule28 : CRule where
  id := "integration.rubi_8_2_r28"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207875
  description := "RUBI 8.2 #28"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:28" "8 Special functions/8.2 Fresnel integral functions.m#28"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #31 -/
def rule31 : CRule where
  id := "integration.rubi_8_2_r31"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "c")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "c"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207878
  description := "RUBI 8.2 #31"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:31" "8 Special functions/8.2 Fresnel integral functions.m#31"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #32 -/
def rule32 : CRule where
  id := "integration.rubi_8_2_r32"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.var "c")) (.var "I1")) (.app2 .mul (.app1 .cos (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207879
  description := "RUBI 8.2 #32"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:32" "8 Special functions/8.2 Fresnel integral functions.m#32"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #33 -/
def rule33 : CRule where
  id := "integration.rubi_8_2_r33"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207880
  description := "RUBI 8.2 #33"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:33" "8 Special functions/8.2 Fresnel integral functions.m#33"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #34 -/
def rule34 : CRule where
  id := "integration.rubi_8_2_r34"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207881
  description := "RUBI 8.2 #34"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:34" "8 Special functions/8.2 Fresnel integral functions.m#34"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #35 -/
def rule35 : CRule where
  id := "integration.rubi_8_2_r35"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.const .pi)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))]
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207882
  description := "RUBI 8.2 #35"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:35" "8 Special functions/8.2 Fresnel integral functions.m#35"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #36 -/
def rule36 : CRule where
  id := "integration.rubi_8_2_r36"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 4) (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))]
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207883
  description := "RUBI 8.2 #36"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:36" "8 Special functions/8.2 Fresnel integral functions.m#36"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #37 -/
def rule37 : CRule where
  id := "integration.rubi_8_2_r37"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.const .pi)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207884
  description := "RUBI 8.2 #37"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:37" "8 Special functions/8.2 Fresnel integral functions.m#37"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #38 -/
def rule38 : CRule where
  id := "integration.rubi_8_2_r38"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 4) (.var "d")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207885
  description := "RUBI 8.2 #38"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:38" "8 Special functions/8.2 Fresnel integral functions.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #39 -/
def rule39 : CRule where
  id := "integration.rubi_8_2_r39"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.int (-2)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207886
  description := "RUBI 8.2 #39"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:39" "8 Special functions/8.2 Fresnel integral functions.m#39"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #40 -/
def rule40 : CRule where
  id := "integration.rubi_8_2_r40"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.int (-2)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207887
  description := "RUBI 8.2 #40"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:40" "8 Special functions/8.2 Fresnel integral functions.m#40"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #41 -/
def rule41 : CRule where
  id := "integration.rubi_8_2_r41"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207888
  description := "RUBI 8.2 #41"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:41" "8 Special functions/8.2 Fresnel integral functions.m#41"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #42 -/
def rule42 : CRule where
  id := "integration.rubi_8_2_r42"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207889
  description := "RUBI 8.2 #42"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:42" "8 Special functions/8.2 Fresnel integral functions.m#42"

/-- The heads `rule42` uses, with their registered meanings. -/
noncomputable def rule42.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #43 -/
def rule43 : CRule where
  id := "integration.rubi_8_2_r43"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))]
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207890
  description := "RUBI 8.2 #43"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:43" "8 Special functions/8.2 Fresnel integral functions.m#43"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #44 -/
def rule44 : CRule where
  id := "integration.rubi_8_2_r44"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))]
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207891
  description := "RUBI 8.2 #44"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:44" "8 Special functions/8.2 Fresnel integral functions.m#44"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #45 -/
def rule45 : CRule where
  id := "integration.rubi_8_2_r45"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207892
  description := "RUBI 8.2 #45"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:45" "8 Special functions/8.2 Fresnel integral functions.m#45"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #46 -/
def rule46 : CRule where
  id := "integration.rubi_8_2_r46"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207893
  description := "RUBI 8.2 #46"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:46" "8 Special functions/8.2 Fresnel integral functions.m#46"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #47 -/
def rule47 : CRule where
  id := "integration.rubi_8_2_r47"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207894
  description := "RUBI 8.2 #47"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:47" "8 Special functions/8.2 Fresnel integral functions.m#47"

/-- The heads `rule47` uses, with their registered meanings. -/
noncomputable def rule47.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #48 -/
def rule48 : CRule where
  id := "integration.rubi_8_2_r48"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207895
  description := "RUBI 8.2 #48"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:48" "8 Special functions/8.2 Fresnel integral functions.m#48"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #49 -/
def rule49 : CRule where
  id := "integration.rubi_8_2_r49"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207896
  description := "RUBI 8.2 #49"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:49" "8 Special functions/8.2 Fresnel integral functions.m#49"

/-- The heads `rule49` uses, with their registered meanings. -/
noncomputable def rule49.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #50 -/
def rule50 : CRule where
  id := "integration.rubi_8_2_r50"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207897
  description := "RUBI 8.2 #50"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:50" "8 Special functions/8.2 Fresnel integral functions.m#50"

/-- The heads `rule50` uses, with their registered meanings. -/
noncomputable def rule50.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #51 -/
def rule51 : CRule where
  id := "integration.rubi_8_2_r51"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:51"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207898
  description := "RUBI 8.2 #51"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:51" "8 Special functions/8.2 Fresnel integral functions.m#51"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #52 -/
def rule52 : CRule where
  id := "integration.rubi_8_2_r52"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:52"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207899
  description := "RUBI 8.2 #52"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:52" "8 Special functions/8.2 Fresnel integral functions.m#52"

/-- The heads `rule52` uses, with their registered meanings. -/
noncomputable def rule52.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #54 -/
def rule54 : CRule where
  id := "integration.rubi_8_2_r54"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207901
  description := "RUBI 8.2 #54"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:54" "8 Special functions/8.2 Fresnel integral functions.m#54"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #55 -/
def rule55 : CRule where
  id := "integration.rubi_8_2_r55"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207902
  description := "RUBI 8.2 #55"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:55" "8 Special functions/8.2 Fresnel integral functions.m#55"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

end

end OSR.Rubi.S8_2
