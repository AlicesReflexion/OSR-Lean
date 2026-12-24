module

public import OSR.HeadSemantics
public import OSR.Heads.ExpIntegralE
public import OSR.Heads.ExpIntegralEi
public import OSR.Heads.LogIntegral
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.3 Exponential integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.3 #1 -/
def rule1 : CRule where
  id := "integration.rubi_8_3_r1"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207903
  description := "RUBI 8.3 #1"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:1" "8 Special functions/8.3 Exponential integral functions.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #1 for `n ≠ 0`. -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_8_3_r1_nondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207903
  description := "RUBI 8.3 #1"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:1" "8 Special functions/8.3 Exponential integral functions.m#1"

/-- The heads `rule1_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule1_nondegenerate.heads : List OSR.HeadSem := rule1.heads

/-- RUBI 8.3 #2 -/
def rule2 : CRule where
  id := "integration.rubi_8_3_r2"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "n", "b"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207904
  description := "RUBI 8.3 #2"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:2" "8 Special functions/8.3 Exponential integral functions.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #4 -/
def rule4 : CRule where
  id := "integration.rubi_8_3_r4"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "n", "b"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0)]
  priority := 207906
  description := "RUBI 8.3 #4"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:4" "8 Special functions/8.3 Exponential integral functions.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #6 -/
def rule6 : CRule where
  id := "integration.rubi_8_3_r6"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207908
  description := "RUBI 8.3 #6"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:6" "8 Special functions/8.3 Exponential integral functions.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #6 for `n` that is not `0`, `-1`, `-2`, …. -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_8_3_r6_nondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .or (.gt (.var "n") (.int 0)) (.nint (.var "n"))]
  priority := 207908
  description := "RUBI 8.3 #6"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:6" "8 Special functions/8.3 Exponential integral functions.m#6"

/-- The heads `rule6_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule6_nondegenerate.heads : List OSR.HeadSem := rule6.heads

/-- RUBI 8.3 #7 -/
def rule7 : CRule where
  id := "integration.rubi_8_3_r7"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.or (.or (.int (.var "m")) (.int (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.int (.var "m")) (.int (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.int (.var "m")) (.gt (.int 0) (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.int 0) (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207909
  description := "RUBI 8.3 #7"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:7" "8 Special functions/8.3 Exponential integral functions.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #7 for `n ≠ 0`. -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_8_3_r7_nondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.or (.or (.int (.var "m")) (.int (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.int (.var "m")) (.int (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.int (.var "m")) (.gt (.int 0) (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.int (.var "m")) (.gt (.int 0) (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.gt (.var "m") (.int 0)) (.int (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.var "n"))) (.gt (.var "m") (.int 0)),
    .or (.or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.var "n"))) (.gt (.int (-1)) (.var "n")),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207909
  description := "RUBI 8.3 #7"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:7" "8 Special functions/8.3 Exponential integral functions.m#7"

/-- The heads `rule7_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule7_nondegenerate.heads : List OSR.HeadSem := rule7.heads

/-- RUBI 8.3 #8 -/
def rule8 : CRule where
  id := "integration.rubi_8_3_r8"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.or (.int (.var "n")) (.gt (.int (-1)) (.var "m")),
    .or (.int (.var "n")) (.gt (.var "n") (.int 0)),
    .or (.gt (.var "n") (.int 0)) (.gt (.int (-1)) (.var "m")),
    .or (.gt (.var "n") (.int 0)) (.gt (.var "n") (.int 0)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207910
  description := "RUBI 8.3 #8"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:8" "8 Special functions/8.3 Exponential integral functions.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #9 -/
def rule9 : CRule where
  id := "integration.rubi_8_3_r9"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207911
  description := "RUBI 8.3 #9"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:9" "8 Special functions/8.3 Exponential integral functions.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.expIntegralE]

/-- RUBI 8.3 #10 -/
def rule10 : CRule where
  id := "integration.rubi_8_3_r10"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:10"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207912
  description := "RUBI 8.3 #10"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:10" "8 Special functions/8.3 Exponential integral functions.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #11 -/
def rule11 : CRule where
  id := "integration.rubi_8_3_r11"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.var "x")) (.app2 .add (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))])))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]
  priority := 207913
  description := "RUBI 8.3 #11"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:11" "8 Special functions/8.3 Exponential integral functions.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi, OSR.Heads.expIntegralE]

/-- RUBI 8.3 #12 -/
def rule12 : CRule where
  id := "integration.rubi_8_3_r12"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207914
  description := "RUBI 8.3 #12"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:12" "8 Special functions/8.3 Exponential integral functions.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #13 -/
def rule13 : CRule where
  id := "integration.rubi_8_3_r13"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207915
  description := "RUBI 8.3 #13"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:13" "8 Special functions/8.3 Exponential integral functions.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #14 -/
def rule14 : CRule where
  id := "integration.rubi_8_3_r14"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207916
  description := "RUBI 8.3 #14"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:14" "8 Special functions/8.3 Exponential integral functions.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #15 -/
def rule15 : CRule where
  id := "integration.rubi_8_3_r15"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207917
  description := "RUBI 8.3 #15"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:15" "8 Special functions/8.3 Exponential integral functions.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #16 -/
def rule16 : CRule where
  id := "integration.rubi_8_3_r16"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))))]
  independent := ["m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207918
  description := "RUBI 8.3 #16"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:16" "8 Special functions/8.3 Exponential integral functions.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #17 -/
def rule18 : CRule where
  id := "integration.rubi_8_3_r17"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.var "d")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207919
  description := "RUBI 8.3 #17"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:17" "8 Special functions/8.3 Exponential integral functions.m#17"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #18 -/
def rule19 : CRule where
  id := "integration.rubi_8_3_r18"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207920
  description := "RUBI 8.3 #18"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:18" "8 Special functions/8.3 Exponential integral functions.m#18"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #19 -/
def rule20 : CRule where
  id := "integration.rubi_8_3_r19"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.var "b") (.var "d")) (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207921
  description := "RUBI 8.3 #19"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:19" "8 Special functions/8.3 Exponential integral functions.m#19"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #20 -/
def rule21 : CRule where
  id := "integration.rubi_8_3_r20"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:20"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .exp (.app2 .mul (.var "a") (.var "d")))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207922
  description := "RUBI 8.3 #20"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:20" "8 Special functions/8.3 Exponential integral functions.m#20"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #21 -/
def rule22 : CRule where
  id := "integration.rubi_8_3_r21"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207923
  description := "RUBI 8.3 #21"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:21" "8 Special functions/8.3 Exponential integral functions.m#21"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #22 -/
def rule23 : CRule where
  id := "integration.rubi_8_3_r22"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .exp (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))),
    (.app2 .mul (.var "e") (.var "x"))]
  priority := 207924
  description := "RUBI 8.3 #22"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:22" "8 Special functions/8.3 Exponential integral functions.m#22"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 8.3 #22 for `m` that is not an integer. -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_8_3_r22_nondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .exp (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .nint (.var "m")]
  priority := 207924
  description := "RUBI 8.3 #22"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:22" "8 Special functions/8.3 Exponential integral functions.m#22"

/-- The heads `rule23_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule23_nondegenerate.heads : List OSR.HeadSem := rule23.heads

/-- RUBI 8.3 #22 for an integer `b d n`: only the branch cut of `ln(c x^n)` is left out. -/
def rule23_integer_shift : CRule where
  id := "integration.rubi_8_3_r22_integer_shift"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .exp (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207924
  description := "RUBI 8.3 #22"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:22" "8 Special functions/8.3 Exponential integral functions.m#22"

/-- The heads `rule23_integer_shift` uses, with their registered meanings. -/
noncomputable def rule23_integer_shift.heads : List OSR.HeadSem := rule23.heads

/-- RUBI 8.3 #23 -/
def rule24 : CRule where
  id := "integration.rubi_8_3_r23"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:23"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207925
  description := "RUBI 8.3 #23"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:23" "8 Special functions/8.3 Exponential integral functions.m#23"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi, OSR.Heads.logIntegral]

/-- RUBI 8.3 #24 -/
def rule25 : CRule where
  id := "integration.rubi_8_3_r24"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.app2 .mul (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207926
  description := "RUBI 8.3 #24"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:24" "8 Special functions/8.3 Exponential integral functions.m#24"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.logIntegral]

/-- RUBI 8.3 #25 -/
def rule26 : CRule where
  id := "integration.rubi_8_3_r25"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207927
  description := "RUBI 8.3 #25"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:25" "8 Special functions/8.3 Exponential integral functions.m#25"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.logIntegral]

/-- RUBI 8.3 #26 -/
def rule27 : CRule where
  id := "integration.rubi_8_3_r26"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "LogIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207928
  description := "RUBI 8.3 #26"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:26" "8 Special functions/8.3 Exponential integral functions.m#26"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.logIntegral]

end

end OSR.Rubi.S8_3
