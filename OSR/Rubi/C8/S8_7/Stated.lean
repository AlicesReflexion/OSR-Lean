module

public import OSR.HeadSemantics
public import OSR.Heads.PolyGamma
public import OSR.Heads.Zeta
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.7 Zeta function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.7 #1 -/
def rule1 : CRule where
  id := "integration.rubi_8_7_r1"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:1"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Zeta"⟩ (.args [(.int 2), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.var "I1")
  integrals := [("I1", (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int 1), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208011
  description := "RUBI 8.7 #1"
  provenance := migrated "rubi:8 Special functions/8.7 Zeta function:1" "8 Special functions/8.7 Zeta function.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyGamma, OSR.Heads.zeta]

/-- RUBI 8.7 #2 -/
def rule2 : CRule where
  id := "integration.rubi_8_7_r2"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1))))
  independent := ["s", "a", "b"]
  conditions := [.ne (.var "s") (.int 1),
    .ne (.var "s") (.int 2),
    .ne (.var "b") (.int 0)]
  priority := 208012
  description := "RUBI 8.7 #2"
  provenance := migrated "rubi:8 Special functions/8.7 Zeta function:2" "8 Special functions/8.7 Zeta function.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.zeta]

/-- RUBI 8.7 #3 -/
def rule3 : CRule where
  id := "integration.rubi_8_7_r3"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.int 2), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int 1), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.rat (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208013
  description := "RUBI 8.7 #3"
  provenance := migrated "rubi:8 Special functions/8.7 Zeta function:3" "8 Special functions/8.7 Zeta function.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.polyGamma, OSR.Heads.zeta]

/-- RUBI 8.7 #4 -/
def rule4 : CRule where
  id := "integration.rubi_8_7_r4"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "s", "a", "b"]
  conditions := [.ne (.var "s") (.int 1),
    .ne (.var "s") (.int 2),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208014
  description := "RUBI 8.7 #4"
  provenance := migrated "rubi:8 Special functions/8.7 Zeta function:4" "8 Special functions/8.7 Zeta function.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.zeta]

/-- RUBI 8.7 #5 -/
def rule5 : CRule where
  id := "integration.rubi_8_7_r5"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "s")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "s", "a", "b"]
  conditions := [.ne (.var "s") (.int 1),
    .ne (.var "s") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208015
  description := "RUBI 8.7 #5"
  provenance := migrated "rubi:8 Special functions/8.7 Zeta function:5" "8 Special functions/8.7 Zeta function.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.zeta]

/-- RUBI 8.7 #5 with the added condition `s ≠ 0` -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_8_7_r5_nondegenerate"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "s")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "s", "a", "b"]
  conditions := [.ne (.var "s") (.int 1),
    .ne (.var "s") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 208015
  description := "RUBI 8.7 #5"
  provenance := migrated "rubi:8 Special functions/8.7 Zeta function:5" "8 Special functions/8.7 Zeta function.m#5"

/-- The heads `rule5_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule5_nondegenerate.heads : List OSR.HeadSem := rule5.heads

end

end OSR.Rubi.S8_7
