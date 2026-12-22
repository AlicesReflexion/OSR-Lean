module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.5.2 Miscellaneous inverse secant: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_5_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.5.2 #19 -/
def rule19 : CRule where
  id := "integration.rubi_5_5_2_r19"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:19"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  priority := 206586
  description := "RUBI 5.5.2 #19"
  provenance := migrated "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:19" "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.5.2 #20 -/
def rule20 : CRule where
  id := "integration.rubi_5_5_2_r20"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:20"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  priority := 206587
  description := "RUBI 5.5.2 #20"
  provenance := migrated "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:20" "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.5.2 #21 -/
def rule21 : CRule where
  id := "integration.rubi_5_5_2_r21"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206588
  description := "RUBI 5.5.2 #21"
  provenance := migrated "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:21" "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 5.5.2 #22 -/
def rule22 : CRule where
  id := "integration.rubi_5_5_2_r22"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206589
  description := "RUBI 5.5.2 #22"
  provenance := migrated "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:22" "5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m#22"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S5_5_2
