module

public import OSR.HeadSemantics
public import OSR.Heads.Gamma
public import OSR.Heads.LogGamma
public import OSR.Heads.PolyGamma
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.6 Gamma functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.6 #10 -/
def rule12 : CRule where
  id := "integration.rubi_8_6_r10"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:10"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int (-2)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.var "b") (.int (-1))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207997
  description := "RUBI 8.6 #10"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:10" "8 Special functions/8.6 Gamma functions.m#10"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.logGamma, OSR.Heads.polyGamma]

/-- RUBI 8.6 #11 -/
def rule13 : CRule where
  id := "integration.rubi_8_6_r11"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int (-2)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int (-2)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207998
  description := "RUBI 8.6 #11"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:11" "8 Special functions/8.6 Gamma functions.m#11"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.logGamma, OSR.Heads.polyGamma]

/-- RUBI 8.6 #12 -/
def rule14 : CRule where
  id := "integration.rubi_8_6_r12"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207999
  description := "RUBI 8.6 #12"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:12" "8 Special functions/8.6 Gamma functions.m#12"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.logGamma]

/-- RUBI 8.6 #13 -/
def rule15 : CRule where
  id := "integration.rubi_8_6_r13"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:13"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.var "b") (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208000
  description := "RUBI 8.6 #13"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:13" "8 Special functions/8.6 Gamma functions.m#13"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.polyGamma]

/-- RUBI 8.6 #13 for `n ≠ 0`. -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_8_6_r13_nondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:13"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.var "b") (.int (-1))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208000
  description := "RUBI 8.6 #13"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:13" "8 Special functions/8.6 Gamma functions.m#13"

/-- The heads `rule15_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule15_nondegenerate.heads : List OSR.HeadSem := rule15.heads

/-- RUBI 8.6 #14 -/
def rule16 : CRule where
  id := "integration.rubi_8_6_r14"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208001
  description := "RUBI 8.6 #14"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:14" "8 Special functions/8.6 Gamma functions.m#14"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.polyGamma]

/-- RUBI 8.6 #14 for `n ≠ 0`. -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_8_6_r14_nondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208001
  description := "RUBI 8.6 #14"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:14" "8 Special functions/8.6 Gamma functions.m#14"

/-- The heads `rule16_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule16_nondegenerate.heads : List OSR.HeadSem := rule16.heads

/-- RUBI 8.6 #15 -/
def rule17 : CRule where
  id := "integration.rubi_8_6_r15"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208002
  description := "RUBI 8.6 #15"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:15" "8 Special functions/8.6 Gamma functions.m#15"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.polyGamma]

/-- RUBI 8.6 #16 -/
def rule18 : CRule where
  id := "integration.rubi_8_6_r16"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208003
  description := "RUBI 8.6 #16"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:16" "8 Special functions/8.6 Gamma functions.m#16"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.polyGamma]

/-- RUBI 8.6 #17 -/
def rule19 : CRule where
  id := "integration.rubi_8_6_r17"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int 0), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .mul (.pow (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1))))
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208004
  description := "RUBI 8.6 #17"
  provenance := migrated "rubi:8 Special functions/8.6 Gamma functions:17" "8 Special functions/8.6 Gamma functions.m#17"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.gamma, OSR.Heads.polyGamma]

end

end OSR.Rubi.S8_6
