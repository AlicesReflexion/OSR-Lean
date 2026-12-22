module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.1.1 (a+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_1_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.1 #32 -/
def rule29 : CRule where
  id := "integration.rubi_4_1_1_1_r32"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "e" (.args [(.var "c"), (.var "d")]))) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.pow (.fn "e" (.args [(.var "c"), (.var "d")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.pow (.fn "e" (.args [(.var "c"), (.var "d")])) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.fn "e" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203862
  description := "RUBI 4.1.1.1 #32"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:32" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#32"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := []

/-- RUBI 4.1.1.1 #33 -/
def rule30 : CRule where
  id := "integration.rubi_4_1_1_1_r33"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "e" (.args [(.var "c"), (.var "d")]))) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.fn "e" (.args [(.var "c"), (.var "d")]))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "e" (.args [(.var "c"), (.var "d")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.pow (.fn "e" (.args [(.var "c"), (.var "d")])) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.fn "e" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203863
  description := "RUBI 4.1.1.1 #33"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:33" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#33"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_1_1_1
