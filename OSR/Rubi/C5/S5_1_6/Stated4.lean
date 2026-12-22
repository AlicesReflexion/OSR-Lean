module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.1.6 Miscellaneous inverse sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_1_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.1.6 #38 -/
def rule38 : CRule where
  id := "integration.rubi_5_1_6_r38"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:38"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arcsin (.fn "u" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))]
  priority := 206109
  description := "RUBI 5.1.6 #38"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:38" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.1.6 #39 -/
def rule39 : CRule where
  id := "integration.rubi_5_1_6_r39"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:39"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arccos (.fn "u" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arccos (.fn "u" (.args [(.var "x")])))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))]
  priority := 206110
  description := "RUBI 5.1.6 #39"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:39" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#39"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.1.6 #40 -/
def rule40 : CRule where
  id := "integration.rubi_5_1_6_r40"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206111
  description := "RUBI 5.1.6 #40"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:40" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#40"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.1.6 #41 -/
def rule41 : CRule where
  id := "integration.rubi_5_1_6_r41"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")])))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206112
  description := "RUBI 5.1.6 #41"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:41" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#41"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S5_1_6
