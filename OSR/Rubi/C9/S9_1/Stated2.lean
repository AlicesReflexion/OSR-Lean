module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.1 Derivative integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S9_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.1 #1 -/
def rule2 : CRule where
  id := "integration.rubi_9_1_r1"; legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.app1 .ln (.var "F"))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.fn "g" (.args [(.var "x")]))))]
  independent := ["c", "F", "a", "b", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208089
  description := "RUBI 9.1 #1"
  provenance := migratedList "rubi:9 Miscellaneous/9.1 Derivative integration rules:1" "9 Miscellaneous/9.1 Derivative integration rules.m#1"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.1 #2 -/
def rule4 : CRule where
  id := "integration.rubi_9_1_r2"; legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208090
  description := "RUBI 9.1 #2"
  provenance := migratedList "rubi:9 Miscellaneous/9.1 Derivative integration rules:2" "9 Miscellaneous/9.1 Derivative integration rules.m#2"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.1 #3 -/
def rule5 : CRule where
  id := "integration.rubi_9_1_r3"; legacyId := some "rubi:9 Miscellaneous/9.1 Derivative integration rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208091
  description := "RUBI 9.1 #3"
  provenance := migratedList "rubi:9 Miscellaneous/9.1 Derivative integration rules:3" "9 Miscellaneous/9.1 Derivative integration rules.m#3"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S9_1
