module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.5.2 Miscellaneous inverse secant: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_5_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.5.2 #17 -/
def rule17 : CRule where
  id := "integration.rubi_5_5_2_r17"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.app1 .arccos (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .sec (.var "x")) (.pow (.var "b") (.int (-1)))))])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app1 .sec (.var "x"))) (.app1 .tan (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["f", "c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 1)]
  priority := 206584
  description := "RUBI 5.5.2 #17"
  provenance := migrated "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:17" "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := []

/-- RUBI 5.5.2 #18 -/
def rule18 : CRule where
  id := "integration.rubi_5_5_2_r18"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.app1 .arcsin (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .csc (.var "x")) (.pow (.var "b") (.int (-1)))))])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app1 .csc (.var "x"))) (.app1 .cot (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["f", "c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 1)]
  priority := 206585
  description := "RUBI 5.5.2 #18"
  provenance := migrated "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:18" "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S5_5_2
