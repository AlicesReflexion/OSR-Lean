module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.1.6 Miscellaneous inverse sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_1_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.1.6 #34 -/
def rule34 : CRule where
  id := "integration.rubi_5_1_6_r34"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.app1 .arcsin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .sin (.var "x")) (.pow (.var "b") (.int (-1)))))])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app1 .cos (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["f", "c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 1)]
  priority := 206105
  description := "RUBI 5.1.6 #34"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:34" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#34"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := []

/-- RUBI 5.1.6 #35 -/
def rule35 : CRule where
  id := "integration.rubi_5_1_6_r35"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.app1 .arccos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .cos (.var "x")) (.pow (.var "b") (.int (-1)))))])) (.pow (.var "f") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app1 .sin (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["f", "c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 1)]
  priority := 206106
  description := "RUBI 5.1.6 #35"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:35" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#35"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S5_1_6
